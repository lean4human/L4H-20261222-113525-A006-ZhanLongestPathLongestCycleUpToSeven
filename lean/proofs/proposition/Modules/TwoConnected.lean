import FewCommon
import LengthBounds

open SimpleGraph

namespace ZhanLongest

theorem cycle_support_card {V : Type} [DecidableEq V] {G : SimpleGraph V} {v}
    {C : G.Walk v v} (hC : C.IsCycle) : C.support.toFinset.card = C.length := by
  have hs : C.support.tail.toFinset = C.support.toFinset := by
    ext u
    simp only [List.mem_toFinset]
    constructor
    · exact List.mem_of_mem_tail
    · intro hu
      rw [← C.cons_tail_support] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [← C.support_tail_of_not_nil hC.not_nil]
        exact C.tail.end_mem_support
      · exact hu
  rw [← hs,List.toFinset_card_of_nodup hC.support_nodup,List.length_tail,Walk.length_support]
  omega

theorem two_common_of_kconnected {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hconn : IsKConnected G k)
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    (hP : IsDetour P) (hC : IsCummerbund C) :
    2 ≤ (P.support.toFinset ∩ C.support.toFinset).card := by
  obtain ⟨hp,hc⟩ := length_bounds hk hconn hP hC
  apply at_least_two_common hk hconn hP hC
  · rw [List.toFinset_card_of_nodup hP.1.support_nodup, Walk.length_support]
    omega
  · rw [cycle_support_card hC.1]
    omega

end ZhanLongest
