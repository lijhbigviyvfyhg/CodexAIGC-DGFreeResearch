import «CodexAIGC.TensorQuotient»

/-!
Independent quoted-import client for the coefficient quotient, explicit
universal property, and descended odd derivation.
-/

open CodexAIGC.KoszulSparseDerivation
open CodexAIGC.TensorQuotient

#check coefficientSetoid
#check TensorQuot
#check polyEq_mulPoly
#check quotient_mul_assoc
#check quotient_left_distrib
#check linearEval_respects_polyEq
#check tensorQuot_universal_property
#check dPoly_respects_polyEq
#check quotientD_leibniz
#check quotientSquareZeroOnGenerators_iff
#check quotientD_square_zero_of_generators

#print axioms polyEq_mulPoly
#print axioms quotient_mul_assoc
#print axioms quotient_left_distrib
#print axioms linearEval_respects_polyEq
#print axioms tensorQuot_universal_property
#print axioms dPoly_respects_polyEq
#print axioms quotientD_leibniz
#print axioms quotientSquareZeroOnGenerators_iff
#print axioms quotientD_square_zero_of_generators
