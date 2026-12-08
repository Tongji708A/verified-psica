import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace VerifiedPSICA.CommutativeDoubleExponentAlignment

/-- DCGT12: client blinding and server reblinding commute. -/
theorem client_blind_commutes_with_server_reblind
    {F : Type*} [Field F] (h_x rC rS : F) :
    (h_x * rC) * rS = (h_x * rS) * rC := by
  ring

/-- DCGT12 commutative blind-reblind-unblind exponent identity:
client unblinding cancels `rC` and yields the server exponent tag. -/
theorem client_unblinding_cancels_rC_and_yields_server_exponent_tag
    {F : Type*} [Field F] (h_x rC rS : F) (hrC : rC ≠ 0) :
    ((h_x * rC) * rS) / rC = h_x * rS := by
  field_simp [hrC]

/-- The same cancellation after the factors have been reordered. -/
theorem unblinding_of_commuted_product_yields_server_exponent_tag
    {F : Type*} [Field F] (h_x rC rS : F) (hrC : rC ≠ 0) :
    ((h_x * rS) * rC) / rC = h_x * rS := by
  field_simp [hrC]

end VerifiedPSICA.CommutativeDoubleExponentAlignment
