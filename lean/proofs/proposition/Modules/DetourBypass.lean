import Target
import SpliceArcs

open SimpleGraph

namespace ZhanLongest

theorem detour_bypass_bound {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} (hp : IsDetour P) {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (W : G.Walk (P.getVert i) (P.getVert j)) (hw : W.IsPath)
    (hmeet : ∀ z ∈ W.support, z ∈ P.support → z = P.getVert i ∨ z = P.getVert j) :
    W.length ≤ j-i := by
  let A := P.take i
  let B := P.drop j
  have hi : i ≤ P.length := hij.le.trans hj
  have hA : A.IsPath := hp.1.take i
  have hB : B.IsPath := hp.1.drop j
  have hAmem {z : V} (hz : z ∈ A.support) : ∃ t ≤ i, P.getVert t = z := by
    obtain ⟨t,ht,ht'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have ht'': t ≤ i := by simpa [A,Walk.take_length, min_eq_left hi] using ht'
    refine ⟨t,ht'',?_⟩
    simpa [A,Walk.take_getVert,min_eq_right ht''] using ht
  have hBmem {z : V} (hz : z ∈ B.support) : ∃ t, j ≤ t ∧ t ≤ P.length ∧ P.getVert t = z := by
    obtain ⟨t,ht,ht'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have ht'' : t ≤ P.length-j := by simpa [B,Walk.drop_length] using ht'
    exact ⟨j+t,by omega,by omega,by simpa [B,Walk.drop_getVert] using ht⟩
  have inj := hp.1.getVert_injOn
  have hAmeet (z) (hzA : z ∈ A.support) (hzW : z ∈ W.support) : z = P.getVert i := by
    obtain ⟨t,ht,he⟩ := hAmem hzA
    have hzP := (P.isSubwalk_take i).support_subset hzA
    rcases hmeet z hzW hzP with he' | he'
    · exact he'
    · have htj := inj (show t ∈ {m : ℕ | m ≤ P.length} from ht.trans hi) hj (he.trans he')
      omega
  have hBmeet (z) (hzW : z ∈ W.support) (hzB : z ∈ B.support) : z = P.getVert j := by
    obtain ⟨t,ht₁,ht₂,he⟩ := hBmem hzB
    have hzP := (P.isSubwalk_drop j).support_subset hzB
    rcases hmeet z hzW hzP with he' | he'
    · have hti := inj ht₂ hi (he.trans he')
      omega
    · exact he'
  have hAB (z) (hzA : z ∈ A.support) (hzB : z ∈ B.support) : False := by
    obtain ⟨r,hr,her⟩ := hAmem hzA
    obtain ⟨s,hs₁,hs₂,hes⟩ := hBmem hzB
    have hrs := inj (show r ∈ {m : ℕ | m ≤ P.length} from hr.trans hi) hs₂ (her.trans hes.symm)
    omega
  have hAW := append_path_of_meet_endpoint hA hw hAmeet
  have hAWB : ((A.append W).append B).IsPath := by
    apply append_path_of_meet_endpoint hAW hB
    intro z hz hzB
    rcases (Walk.mem_support_append_iff A W).mp hz with hzA | hzW
    · exact (hAB z hzA hzB).elim
    · exact hBmeet z hzW hzB
  have hmax := hp.2 a b ((A.append W).append B) hAWB
  simp only [Walk.length_append, A, B, Walk.take_length, Walk.drop_length, min_eq_left hi] at hmax
  omega

theorem detour_bypass_forces_long_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b v : V}
    {P : G.Walk a b} (hp : IsDetour P) {C : G.Walk v v} (hc : IsCummerbund C)
    {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (W : G.Walk (P.getVert i) (P.getVert j)) (hw : W.IsPath)
    (hmeet : ∀ z ∈ W.support, z ∈ P.support → z = P.getVert i ∨ z = P.getVert j)
    (hW : C.length < 2 * W.length) : False := by
  have hbound := detour_bypass_bound hp hij hj W hw hmeet
  obtain ⟨M,hM,hlen,hmem⟩ := subpath_index (P := P) hij.le hj
  have hm : M.IsPath := by rw [hM, Walk.isPath_copy]; exact (hp.1.drop i).take (j-i)
  have hmP : M.support ⊆ P.support := by
    intro z hz
    obtain ⟨t,_,_,rfl⟩ := (hmem z).mp hz
    exact P.getVert_mem_support t
  have hcyc : (M.append W.reverse).IsCycle := by
    apply cycle_of_two_paths hm hw.reverse
    · intro z hzM hzW
      rw [Walk.support_reverse,List.mem_reverse] at hzW
      exact hmeet z hzW (hmP hzM)
    · rw [hlen, Walk.length_reverse]
      have hcl := hc.1.three_le_length
      omega
  have hmax := hc.2 _ (M.append W.reverse) hcyc
  rw [Walk.length_append,Walk.length_reverse,hlen] at hmax
  omega

end ZhanLongest
