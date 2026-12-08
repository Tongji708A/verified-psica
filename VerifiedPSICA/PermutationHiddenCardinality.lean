import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace VerifiedPSICA.PermutationHiddenCardinality

/-- An injective map sends the intersection of two finite sets onto the intersection of their images. -/
lemma image_inter_eq_inter_image_of_injective
    {α β : Type*} [DecidableEq α] [DecidableEq β] (C S : Finset α) (f : α → β)
    (hf : Function.Injective f) :
    (C ∩ S).image f = C.image f ∩ S.image f := by
  ext b
  constructor
  · intro hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rcases Finset.mem_inter.mp ha with ⟨haC, haS⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨a, haC, rfl⟩, Finset.mem_image.mpr ⟨a, haS, rfl⟩⟩
  · intro hb
    rcases Finset.mem_inter.mp hb with ⟨hbC, hbS⟩
    rcases Finset.mem_image.mp hbC with ⟨a, haC, rfl⟩
    rcases Finset.mem_image.mp hbS with ⟨a', haS, hfeq⟩
    have haa : a = a' := hf hfeq.symm
    subst haa
    exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨haC, haS⟩, rfl⟩

/-- Injectivity makes the image of a finite set the same size as the set itself. -/
lemma card_image_eq_of_injective
    {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → β) (hf : Function.Injective f) :
    (T.image f).card = T.card :=
  Finset.card_image_of_injective T hf

/-- DCGT12: an injective tag encoding preserves the exact cardinality of a tag-set intersection. -/
theorem injective_tag_encoding_preserves_exact_intersection_cardinality
    {α β : Type*} [DecidableEq α] [DecidableEq β] (C S : Finset α) (f : α → β)
    (hf : Function.Injective f) :
    (C.image f ∩ S.image f).card = (C ∩ S).card := by
  rw [← image_inter_eq_inter_image_of_injective C S f hf]
  exact card_image_eq_of_injective (C ∩ S) f hf

end VerifiedPSICA.PermutationHiddenCardinality
