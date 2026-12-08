import Mathlib.Data.Finset.Card

namespace VerifiedPSICA.InclusionExclusionUnionLaw

/-- DCGT12: inclusion-exclusion in additive form, before the natural-number subtraction. -/
theorem union_card_add_inter_card_eq_sum
    {α : Type*} [DecidableEq α] (C S : Finset α) :
    (C ∪ S).card + (C ∩ S).card = C.card + S.card :=
  Finset.card_union_add_card_inter C S

/-- The PSI-CA intersection size never exceeds the client set size. -/
theorem psica_intersection_card_le_client
    {α : Type*} [DecidableEq α] (C S : Finset α) :
    (C ∩ S).card ≤ C.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- DCGT12: the cardinality of a private set union is fixed by the two set sizes
and the intersection size recovered from PSI-CA. -/
theorem union_cardinality_determined_by_set_sizes_and_psica
    {α : Type*} [DecidableEq α] (C S : Finset α) :
    (C ∪ S).card = C.card + S.card - (C ∩ S).card :=
  Nat.eq_sub_of_add_eq (union_card_add_inter_card_eq_sum C S)

end VerifiedPSICA.InclusionExclusionUnionLaw
