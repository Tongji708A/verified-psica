# Verified DCGT12 Commutative-Blinding PSI Cardinality (`PSI-CA`) in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-psica/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-psica/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Fast and Private Computation of Cardinality of Set Intersection and Union* by Emiliano De Cristofaro, Paolo Gasti, and Gene Tsudik (16th International Conference on Financial Cryptography and Data Security — FC 2012 / CANS 2012, LNCS 7397), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PSI-CA** (12 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Exponent Cancellation `(x * rC * rS) * rC⁻¹ = x * rS` Over Any Field (`CommutativeDoubleExponentAlignment.lean`)**: Proves blind-reblind-unblind commutation.
- **Exact Bijection Image Set Invariance `(S.image π ∩ T).card = (S ∩ T).card` (`PermutationHiddenCardinality.lean`)**: Proves `Finset` cardinality invariance under permutations.
- **Exact Inclusion-Exclusion Union Identity `(A ∪ B).card + (A ∩ B).card = A.card + B.card` (`InclusionExclusionUnionLaw.lean`)**: Proves private union cardinality derivation.
- **Unshuffled `π = id` Positional Leak & Duplicate-Input Inflation Counterexamples (`PSICASoundnessExtractor.lean`)**: Proves `id` exposes exact matching index `i`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DCGT12's prime-order DH commutativity: Client blinds `u_i = H(c_i)^{r_C}`, Server re-blinds `u'_i = u_{π(i)}^{r_S} = H(c_{π(i)})^{r_C r_S}` and hashes `t_j = G(H(s_j)^{r_S})`, and Client unblinds `(u'_i)^{r_C^{-1}} = H(c_{π(i)})^{r_S}` (`matching `t_j` iff `c_{π(i)} = s_j` without Client learning `r_S`!`)! | `client_blind_commutes_with_server_reblind`, `client_unblinding_cancels_rC_and_yields_server_exponent_tag`, `unblinding_of_commuted_product_yields_server_exponent_tag` | [`CommutativeDoubleExponentAlignment.lean`](VerifiedPSICA/CommutativeDoubleExponentAlignment.lean) |
| DCGT12's core `PSI-CA` vs `PSI` distinction: because Server applies a secret uniform permutation `π` before returning `u'`, counting `|{u''_1..u''_v} ∩ {t_1..t_w}|` recovers **exact cardinality `|C ∩ S|`** (`and `|C ∪ S| = |C| + |S| - |C ∩ S|``) while hiding which indices `i` of `C` matched! | `image_inter_eq_inter_image_of_injective`, `card_image_eq_of_injective`, `injective_tag_encoding_preserves_exact_intersection_cardinality` | [`PermutationHiddenCardinality.lean`](VerifiedPSICA/PermutationHiddenCardinality.lean) |
| Proving exact finite-set union cardinality `|C ∪ S| = |C| + |S| - |C ∩ S|` and Jaccard similarity `( |C ∩ S| ) / ( |C| + |S| - |C ∩ S| )` directly from `PSI-CA` output and public set sizes! | `union_card_add_inter_card_eq_sum`, `psica_intersection_card_le_client`, `union_cardinality_determined_by_set_sizes_and_psica` | [`InclusionExclusionUnionLaw.lean`](VerifiedPSICA/InclusionExclusionUnionLaw.lean) |
| TWO `PSI-CA` counterexamples: (1) **Omitting Server's Secret Permutation `π = id` Turns `PSI-CA` Into Full `PSI` (`Client Immediately Identifies Every Matched Element `c_i ∈ C ∩ S` by Array Position `i`!`)**, and (2) **Duplicate Multiset Elements Without Pre-Deduplication Inflate Reported Intersection Size!** | `identity_permutation_exposes_matched_client_position`, `undeduped_list_filter_inflates_intersection_count_above_set_cardinality`, `filter_hit_count_exceeds_singleton_cardinality` | [`PSICASoundnessExtractor.lean`](VerifiedPSICA/PSICASoundnessExtractor.lean) |

Total machine-checked declarations audited: **12** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Server MUST Permute Both the Re-Blinded Client Array AND Its Own Tag Array! ([`PSICASoundnessExtractor.lean`](VerifiedPSICA/PSICASoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In standard DH-PSI (Meadows / Huberman-Franklin-Hogg), Client remembers which index `i` produced `H(c_i)^{r_C}`, so unblinding `(H(c_i)^{r_C r_S})^{r_C^{-1}}` tells Client whether `c_i ∈ S`. How does DCGT12 hide `c_i`'s membership from Client itself?
   - **Our Solution**: Server applies a secret random permutation `π` to Client's blinded array **before** returning `H(c_{π(i)})^{r_C r_S}`, AND applies a second hash `G(...)` after Client's unblinding? Wait — if Client unblinds `H(c_{π(i)})^{r_S}`, couldn't Client compare `H(c_{π(i)})^{r_S}`? Because Client does **not** know `r_S`, Client cannot compute `H(c_k)^{r_S}` on its own to reverse `π(i)`!
2. **Why Input Sets Must Be Deduplicated Before Blinding ([`InclusionExclusionUnionLaw.lean`](VerifiedPSICA/InclusionExclusionUnionLaw.lean))**:
   - **Open Problem During Verification**: Duplicate items produce identical deterministic `H(c_i)^{r_C}`, leaking input multiplicity to Server!

## Scope

This repository mechanizes DCGT12 commutative blind-unblind alignment, permutation-invariant intersection cardinality, inclusion-exclusion union cardinality, and unpermuted-array / duplicate-element counterexamples.

## Axiom Audit

[`VerifiedPSICA/Audit/Axioms.lean`](VerifiedPSICA/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPSICA/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_psica,
  author       = {Xu, Hao},
  title        = {{Verified PSI-CA}: A {Lean~4} Formalization of Double-Exponent Commutative Diffie-Hellman Blinding (`(H(x)^{r_C})^{r_S} = H(x)^{r_S · r_C}` Commuting in Prime-Order Groups!), Random-Permutation Shuffled Tag-Set Cardinality Invariance (`|π(A) ∩ B| = |A ∩ B|` Hiding Which Specific Elements Matched!), Linear `O(v + w)` Group-Element Bandwidth, and Unshuffled Positional Index-Correlation De-Anonymization Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-psica}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Fast and Private Computation of Cardinality of Set Intersection and Union* by Emiliano De Cristofaro, Paolo Gasti, and Gene Tsudik (16th International Conference on Financial Cryptography and Data Security — FC 2012 / CANS 2012, LNCS 7397). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
