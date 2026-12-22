import RouteSelection

open Finset

namespace ZhanLongest

theorem pair_weight_eq {t g : ℕ} (C : OrderCertificate t g) (hC : C.ToursValid)
    {weight : Fin (2*t) → ℤ} {c : ℤ}
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid C.ends → trackWeight weight T.tracks ≤ c)
    {j k : Fin (2*t)} {a : Fin t × Fin t} (hp : C.parallelPair j k a) :
    weight j = weight k := by
  classical
  obtain ⟨_,_,hopp,honly⟩ := hp
  have hg : C.groups j = C.groups k := hopp.1
  have hn : C.sides j ≠ C.sides k := hopp.2
  let pick (b : Bool) (g : Fin g) := if g = C.groups j then b else false
  let U := C.selected (pick (C.sides j))
  let W := C.selected (pick (C.sides k))
  have hj : j ∈ U := by simp [U,selected_contains_iff,pick]
  have hk : k ∈ W := by simp [W,selected_contains_iff,pick,← hg]
  have hU : U.Nodup := (List.nodup_finRange _).filter _
  have hW : W.Nodup := (List.nodup_finRange _).filter _
  have hmem (x : Fin (2*t)) (hx : C.groups x = C.groups j) :
      (x ∈ U ↔ x = j) ∧ (x ∈ W ↔ x = k) := by
    have hjk : j ≠ k := fun h => hn (congrArg C.sides h)
    rcases honly x hx with h | h
    · rw [h]
      simp [U,W,selected_contains_iff,pick,hn,hjk]
    · rw [h]
      simp [U,W,selected_contains_iff,pick,← hg,Ne.symm hn,hjk.symm]
  have he : (U.erase j).Perm (W.erase k) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (hU.erase _) (hW.erase _)
    ext x
    rw [List.mem_toFinset,List.mem_toFinset,hU.mem_erase_iff,hW.mem_erase_iff]
    by_cases hx : C.groups x = C.groups j
    · rw [(hmem x hx).1,(hmem x hx).2]
      simp
    · have hnj : x ≠ j := by intro h; exact hx (congrArg C.groups h)
      have hnk : x ≠ k := by intro h; exact hx ((congrArg C.groups h).trans hg.symm)
      simp [hnj,hnk,U,W,selected_contains_iff,pick,hx]
  have h₁ : trackWeight weight U = c := selected_weight C hC hweight hmax _
  have h₂ : trackWeight weight W = c := selected_weight C hC hweight hmax _
  have h₃ := trackWeight_perm weight (List.perm_cons_erase hj)
  have h₄ := trackWeight_perm weight (List.perm_cons_erase hk)
  have h₅ := trackWeight_perm weight he
  change trackWeight weight U = weight j + trackWeight weight (U.erase j) at h₃
  change trackWeight weight W = weight k + trackWeight weight (W.erase k) at h₄
  omega

theorem disjoint_certificate_weight {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {weight : Fin (2*t) → ℤ} {i j : Fin (2*t)} {c : ℤ} (hij : i ≠ j)
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (ew : Fin t × Fin t → ℤ)
    (he : ∀ k, k ≠ i → k ≠ j → ew (ends k) = weight k)
    {R : DisjointExchangeCertificate t} (hR : R.Valid ends i j) :
    ((endPairs false R.firstPath).map ew).sum +
      ((endPairs false R.secondPath).map ew).sum + weight i + weight j = 2*c := by
  let all := List.finRange (2*t)
  let rest := (all.erase i).erase j
  have hi : i ∈ all := List.mem_finRange _
  have hj : j ∈ all.erase i := (List.nodup_finRange _).mem_erase_iff.mpr
    ⟨hij.symm,List.mem_finRange _⟩
  have hfor (k) (hk : k ∈ rest) : ew (ends k) = weight k := by
    have hj' := ((List.nodup_finRange (2*t)).erase i).mem_erase_iff.mp hk
    have hi' := (List.nodup_finRange (2*t)).mem_erase_iff.mp hj'.2
    exact he k hi'.1 hj'.1
  have hp := hR.2.2.2.map ew
  have hsum := hp.sum_eq
  rw [List.map_append,List.sum_append,List.map_map] at hsum
  have hmaps : rest.map (ew ∘ ends) = rest.map weight := List.map_congr_left hfor
  change _ = (rest.map (ew ∘ ends)).sum at hsum
  rw [hmaps] at hsum
  change _ = trackWeight weight rest at hsum
  have h₁ := trackWeight_perm weight (List.perm_cons_erase hi)
  have h₂ := trackWeight_perm weight (List.perm_cons_erase hj)
  change trackWeight weight all = weight i + trackWeight weight (all.erase i) at h₁
  change trackWeight weight (all.erase i) = weight j + trackWeight weight rest at h₂
  change trackWeight weight all = _ at hweight
  omega

end ZhanLongest
