/- Copyright (c) 2026. Apache-2.0; see LICENSE and NOTICE. -/
import Bridge.SpansBridge

-- Upstream anchors
#print axioms OAI.SidorenkoCounterexample.nondirectPairProfile_card_bound
#print axioms Sidorenko.placed_residual_constant_28
#print axioms Sidorenko.placed_nondirect_exponent_transfer_24
#print axioms Sidorenko.placed_nondirect_exponent_transfer_29_17
#print axioms Sidorenko.placed_defect_profile_identity

-- Bridge: exact correspondence & support extraction
#print axioms SidorenkoSpansBridge.pairIndex_spec
#print axioms SidorenkoSpansBridge.pairIndex_sep_one
#print axioms SidorenkoSpansBridge.pairIndex_injective_on_allowed
#print axioms SidorenkoSpansBridge.allowed_covers_sep_one
#print axioms SidorenkoSpansBridge.support_of_separationExcess_zero

-- Bridge: parametric residual-to-count theorem & concrete bounds
#print axioms SidorenkoSpansBridge.nondirectPairProfile_card_bound_of_residual_bound
#print axioms SidorenkoSpansBridge.nondirectPairProfile_card_bound_28
#print axioms SidorenkoSpansBridge.nondirectPairProfile_card_bound_20_of_ge_28
#print axioms SidorenkoSpansBridge.nondirectPairProfile_card_bound_13_of_ge_29

-- Tail gain corollaries (supported pairs: S ≤ 84, gain (2/3)*S ≤ 56 < 66)
#print axioms SidorenkoSpansBridge.residual_gain_bound_supported_28
#print axioms SidorenkoSpansBridge.residual_gain_bound_supported_20
#print axioms SidorenkoSpansBridge.residual_gain_bound_supported_13
