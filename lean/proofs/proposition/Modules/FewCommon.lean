import DisjointConnectors
import DetourBypass

open SimpleGraph

namespace ZhanLongest

theorem detour_cycle_common_two_of_connectors {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    (hp : IsDetour P) (hc : IsCummerbund C)
    (q r : Connector G {x | x ∈ P.support} {y | y ∈ C.support})
    (hd : ∀ z ∈ q.walk.support, z ∉ r.walk.support)
    (hcommon : ∀ z ∈ P.support, z ∈ C.support → z = q.first ∧ z = q.last)
    (hrpos : 0 < r.walk.length) : False := by
  have hfirst : q.first ≠ r.first := by
    intro e
    apply hd q.first q.walk.start_mem_support
    rw [e]
    exact r.walk.start_mem_support
  have hlast : q.last ≠ r.last := by
    intro e
    apply hd q.last q.walk.end_mem_support
    rw [e]
    exact r.walk.end_mem_support
  obtain ⟨A,hA,hAc,hAlen⟩ := long_cycle_arc hc.1 q.last_mem r.last_mem hlast
  have hqA : (q.walk.append A).IsPath := by
    apply append_path_of_meet_endpoint q.isPath hA
    intro z hzq hzA
    have hzC := hAc hzA
    by_cases hzx : z = q.first
    · exact (hcommon z (hzx ▸ q.first_mem) hzC).2
    · by_contra hzy
      exact q.internal z hzq hzx hzy (Or.inr hzC)
  have hqAr : ((q.walk.append A).append r.walk.reverse).IsPath := by
    apply append_path_of_meet_endpoint hqA r.isPath.reverse
    intro z hzqA hzr
    rw [Walk.support_reverse, List.mem_reverse] at hzr
    rcases (Walk.mem_support_append_iff _ _).mp hzqA with hzq | hzA
    · exact (hd z hzq hzr).elim
    · have hzC := hAc hzA
      by_cases hzx : z = r.first
      · have he := (hcommon z (hzx ▸ r.first_mem) hzC).1
        exact (hd z (he ▸ q.walk.start_mem_support) hzr).elim
      · by_contra hzy
        exact r.internal z hzr hzx hzy (Or.inr hzC)
  let W := (q.walk.append A).append r.walk.reverse
  have hWlen : C.length < 2 * W.length := by
    simp only [W, Walk.length_append, Walk.length_reverse]
    omega
  have hmeet (z) (hz : z ∈ W.support) (hzP : z ∈ P.support) :
      z = q.first ∨ z = r.first := by
    have hq (hz : z ∈ q.walk.support) : z = q.first := by
      by_contra hzx
      by_cases hzy : z = q.last
      · exact hzx (hcommon z hzP (hzy ▸ q.last_mem)).1
      · exact q.internal z hz hzx hzy (Or.inl hzP)
    rcases (Walk.mem_support_append_iff _ _).mp hz with hzQA | hzR
    · rcases (Walk.mem_support_append_iff _ _).mp hzQA with hzQ | hzA
      · exact Or.inl (hq hzQ)
      · exact Or.inl (hcommon z hzP (hAc hzA)).1
    · rw [Walk.support_reverse, List.mem_reverse] at hzR
      by_cases hzx : z = r.first
      · exact Or.inr hzx
      · by_cases hzy : z = r.last
        · exact Or.inl (hcommon z hzP (hzy ▸ r.last_mem)).1
        · exact (r.internal z hzR hzx hzy (Or.inl hzP)).elim
  obtain ⟨i, hi, hiP⟩ := Walk.mem_support_iff_exists_getVert.mp q.first_mem
  obtain ⟨j, hj, hjP⟩ := Walk.mem_support_iff_exists_getVert.mp r.first_mem
  have hij : i ≠ j := by
    intro he
    exact hfirst (hi.symm.trans (he ▸ hj))
  rcases lt_or_gt_of_ne hij with hij | hji
  · let W' := W.copy hi.symm hj.symm
    apply detour_bypass_forces_long_cycle hp hc hij hjP W'
    · simpa only [W', Walk.isPath_copy] using hqAr
    · intro z hz hzP
      rw [Walk.support_copy] at hz
      simpa only [hi,hj] using hmeet z hz hzP
    · simpa only [W', Walk.length_copy] using hWlen
  · let W' := W.reverse.copy hj.symm hi.symm
    apply detour_bypass_forces_long_cycle hp hc hji hiP W'
    · simpa only [W', Walk.isPath_copy] using hqAr.reverse
    · intro z hz hzP
      rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
      simpa only [hi,hj,or_comm] using hmeet z hz hzP
    · simpa only [W', Walk.length_copy,Walk.length_reverse] using hWlen

theorem at_least_two_common {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hconn : IsKConnected G k)
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    (hp : IsDetour P) (hc : IsCummerbund C)
    (hP : k ≤ P.support.toFinset.card) (hC : k ≤ C.support.toFinset.card) :
    2 ≤ (P.support.toFinset ∩ C.support.toFinset).card := by
  classical
  let A := P.support.toFinset
  let B := C.support.toFinset
  let S := A ∩ B
  change 2 ≤ S.card
  by_contra! hS
  rcases Nat.lt_or_ge 0 S.card with hpos | hzero
  · have hsone : S.card = 1 := by omega
    obtain ⟨s,hS'⟩ := Finset.card_eq_one.mp hsone
    have hcommon (z : V) (hz : z ∈ P.support) (hz' : z ∈ C.support) : z = s := by
      have hm : z ∈ S := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz,List.mem_toFinset.mpr hz'⟩
      rw [hS',Finset.mem_singleton] at hm
      exact hm
    have hsmem : s ∈ S := by simp [hS']
    have hsP : s ∈ P.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsmem).1
    have hsC : s ∈ C.support := List.mem_toFinset.mp (Finset.mem_inter.mp hsmem).2
    have hSlt : S.card < k := by omega
    obtain ⟨x,hx,hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card (hSlt.trans_le hP)
    obtain ⟨y,hy,hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card (hSlt.trans_le hC)
    obtain ⟨r,hr⟩ := exists_connector_avoiding (A := {x | x ∈ P.support})
      (B := {x | x ∈ C.support}) (S := (↑S : Set V))
      (hconn.2 S hSlt) ⟨x,List.mem_toFinset.mp hx,hxS⟩ ⟨y,List.mem_toFinset.mp hy,hyS⟩
    let q : Connector G {x | x ∈ P.support} {x | x ∈ C.support} :=
      ⟨s,s,Walk.nil,hsP,hsC,by simp,by simp⟩
    let r' : Connector G {x | x ∈ P.support} {x | x ∈ C.support} :=
      ⟨r.first,r.last,r.walk,r.first_mem.1,r.last_mem.1,r.isPath,by
        intro z hz hzx hzy hmem
        apply r.internal z hz hzx hzy
        exact hmem.imp (fun h => ⟨h,hr z hz⟩) (fun h => ⟨h,hr z hz⟩)⟩
    have hrpos : 0 < r'.walk.length := by
      apply connector_pos_of_disjoint (p := r)
      apply Set.disjoint_left.mpr
      intro z hzP hzC
      exact hzP.2 (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzP.1,List.mem_toFinset.mpr hzC.1⟩)
    apply detour_cycle_common_two_of_connectors hp hc q r' ?_ ?_ hrpos
    · intro z hz hz'
      have he : z = s := by simpa [q] using hz
      exact hr z hz' (by rw [he]; exact hsmem)
    · intro z hz hz'
      exact ⟨hcommon z hz hz',hcommon z hz hz'⟩
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨q,r,hd⟩ := two_connectors_of_kconnected hk hconn hP hC
    have hdis : Disjoint (↑A : Set V) (↑B : Set V) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      have hm : z ∈ S := Finset.mem_inter.mpr ⟨hz,hz'⟩
      simp [hSempty] at hm
    let q' : Connector G {x | x ∈ P.support} {x | x ∈ C.support} :=
      ⟨q.first,q.last,q.walk,List.mem_toFinset.mp q.first_mem,List.mem_toFinset.mp q.last_mem,
        q.isPath,by
          intro z hz hzx hzy hmem
          exact q.internal z hz hzx hzy (hmem.imp List.mem_toFinset.mpr List.mem_toFinset.mpr)⟩
    let r' : Connector G {x | x ∈ P.support} {x | x ∈ C.support} :=
      ⟨r.first,r.last,r.walk,List.mem_toFinset.mp r.first_mem,List.mem_toFinset.mp r.last_mem,
        r.isPath,by
          intro z hz hzx hzy hmem
          exact r.internal z hz hzx hzy (hmem.imp List.mem_toFinset.mpr List.mem_toFinset.mpr)⟩
    apply detour_cycle_common_two_of_connectors hp hc q' r' hd ?_ (connector_pos_of_disjoint hdis r)
    intro z hz hz'
    exact (Set.disjoint_left.mp hdis (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr hz')).elim

end ZhanLongest
