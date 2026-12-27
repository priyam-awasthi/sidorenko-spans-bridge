#!/usr/bin/env python3
"""Static integrity and forbidden-token check for sidorenko-spans-bridge."""
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|axiom|unsafe|extern|implemented_by|native_decide|partial)\b"
)


def strip_lean_comments(src: str) -> str:
    """Strip Lean line comments (--) and nested block comments (/- ... -/)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        elif depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        elif depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
        elif depth == 0 and ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif depth == 0:
            out.append(ch)
            i += 1
        else:
            if ch == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_delimiters(text: str, rel: str) -> list[str]:
    errs = []
    pairs = {"(": ")", "[": "]", "{": "}"}
    closing = {v: k for k, v in pairs.items()}
    stack = []
    line = 1
    in_str = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            elif ch == "\n":
                line += 1
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch == "\n":
            line += 1
        elif ch in pairs:
            stack.append((ch, line))
        elif ch in closing:
            if not stack or stack[-1][0] != closing[ch]:
                errs.append(f"{rel}:{line}: unmatched '{ch}'")
                return errs
            stack.pop()
        i += 1
    if stack:
        ch, ln = stack[-1]
        errs.append(f"{rel}:{ln}: unclosed '{ch}'")
    return errs


def sha256(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    errors = []
    lean_files = []
    junk_files = []
    for dirpath, dirnames, filenames in os.walk(ROOT):
        if os.path.abspath(dirpath) == ROOT and ".git" in dirnames:
            dirnames.remove(".git")
        for name in dirnames + filenames:
            full = os.path.join(dirpath, name)
            rel = os.path.relpath(full, ROOT)
            if name in (".DS_Store", "__pycache__", ".git"):
                junk_files.append(rel)
            if os.path.islink(full):
                errors.append(f"symlink not allowed: {rel}")
        for name in filenames:
            if name.endswith(".lean"):
                lean_files.append(os.path.join(dirpath, name))

    if junk_files:
        errors.append(f"junk entries found: {junk_files}")

    lean_files.sort()
    for path in lean_files:
        rel = os.path.relpath(path, ROOT)
        src = open(path, encoding="utf-8").read()
        code = strip_lean_comments(src)
        for m in FORBIDDEN_RE.finditer(code):
            ln = code[: m.start()].count("\n") + 1
            errors.append(f"{rel}:{ln}: forbidden token '{m.group(1)}'")
        if rel.startswith("Bridge/") or rel == "Audit.lean":
            errors.extend(check_delimiters(code, rel))

    # Check Bridge/SpansBridge.lean imports and toolchain pin
    tc = open(os.path.join(ROOT, "lean-toolchain")).read().strip()
    if tc != "leanprover/lean4:v4.34.1":
        errors.append(f"unexpected lean-toolchain: {tc}")

    lake = open(os.path.join(ROOT, "lakefile.toml")).read()
    if "d13f23b723b8a846827a245b89c10fc7d3f11612" not in lake:
        errors.append("lakefile.toml missing pinned Mathlib rev d13f23b7...")
    if "autoImplicit = false" not in lake:
        errors.append("lakefile.toml missing autoImplicit = false")

    # Verify expected upstream file counts
    oai_dir = os.path.join(ROOT, "OAI", "Combinatorics", "Sidorenko")
    oai_files = sorted(f for f in os.listdir(oai_dir) if f.endswith(".lean"))
    if len(oai_files) != 16:
        errors.append(f"expected 16 OpenAI files, found {len(oai_files)}")

    mvp_dir = os.path.join(ROOT, "Sidorenko")
    mvp_files = sorted(f for f in os.listdir(mvp_dir) if f.endswith(".lean"))
    if len(mvp_files) != 7:
        errors.append(f"expected 7 mvp593 files, found {len(mvp_files)}")

    # Print key SHA-256 digests
    for rel in [
        "OAI/Combinatorics/Sidorenko/Spans.lean",
        "Sidorenko/ResidualBridge.lean",
        "Bridge/SpansBridge.lean",
        "Audit.lean",
    ]:
        print(f"SHA256 {rel}: {sha256(os.path.join(ROOT, rel))}")

    if errors:
        print("FAIL:")
        for e in errors:
            print("  -", e)
        return 1

    print(f"PASS: {len(lean_files)} .lean files, 0 forbidden tokens, balanced delimiters, pins verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
