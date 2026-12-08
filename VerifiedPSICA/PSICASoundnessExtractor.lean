namespace VerifiedPSICA.PSICASoundnessExtractor

syntax "![" term "," term "," term "]" : term

macro_rules
  | `(![$a:term, $b:term, $c:term]) =>
    `(fun i : Fin 3 =>
        match i with
        | 0 => $a
        | 1 => $b
        | 2 => $c)

/-- Unpermuted return array: the value at index `1` is exactly the matched element, and index `0` is not. -/
theorem identity_permutation_exposes_matched_client_position :
    let arr : Fin 3 → Nat := ![10, 20, 30]
    arr 1 = 20 ∧ arr 0 ≠ 20 := by
  decide

/-- Duplicate multiset elements: filtering on `5` counts two hits, which is strictly above set cardinality `1`. -/
theorem undeduped_list_filter_inflates_intersection_count_above_set_cardinality :
    ([5, 5, 9].filter (fun x => x == 5)).length = 2 ∧ 2 > 1 := by
  decide

/-- The same duplicate filter is strictly larger than one distinct hit. -/
theorem filter_hit_count_exceeds_singleton_cardinality :
    ([5, 5, 9].filter (fun x => x == 5)).length > 1 := by
  decide

end VerifiedPSICA.PSICASoundnessExtractor
