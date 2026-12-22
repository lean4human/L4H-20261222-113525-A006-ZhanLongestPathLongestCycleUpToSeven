import Connectors
import D5.S3.Combinatorics.Graph.Walks.MengerCertificates

open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks.MengerCertificates

namespace ZhanLongest

theorem no_small_separator {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {k : ℕ} (hc : IsKConnected G k)
    (hA : k ≤ A.card) (hB : k ≤ B.card)
    {S : Finset V} (hS : S.card < k) : ¬ Separates G A B S := by
  intro hs
  obtain ⟨a,ha,has⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS.trans_le hA)
  obtain ⟨b,hb,hbs⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS.trans_le hB)
  have hconn := hc.2 S hS
  let inclusion : (G.induce (↑S : Set V)ᶜ) →g G :=
    {toFun := Subtype.val, map_rel' := fun h => h}
  obtain ⟨q⟩ := hconn ⟨a,has⟩ ⟨b,hbs⟩
  obtain ⟨z,hzs,hz⟩ := hs a ha b hb (q.map inclusion)
  rw [Walk.support_map] at hz
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
  exact w.property hzs

theorem two_connectors_of_kconnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    (hk : 2 ≤ k) (hc : IsKConnected G k) (hA : k ≤ A.card) (hB : k ≤ B.card) :
    ∃ p q : Connector G (↑A : Set V) (↑B : Set V),
      ∀ z ∈ p.walk.support, z ∉ q.walk.support := by
  obtain ⟨⟨X,hX,a,b,p,hp,hdisj⟩,_⟩ :=
    exists_separator_paths_and_weak_duality G A B
  have hXk : k ≤ X.card := by
    by_contra! hsmall
    exact no_small_separator hc hA hB hsmall hX
  let i : Fin X.card := ⟨0,by omega⟩
  let j : Fin X.card := ⟨1,by omega⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    change (0:ℕ)=1 at he
    omega
  obtain ⟨q₀,h₀⟩ := trim_connector (p i) (A := (↑A : Set V)) (B := (↑B : Set V))
    (hp i).1 (hp i).2.1
  obtain ⟨q₁,h₁⟩ := trim_connector (p j) (A := (↑A : Set V)) (B := (↑B : Set V))
    (hp j).1 (hp j).2.1
  exact ⟨q₀,q₁,fun z hz₀ hz₁ => hdisj i j hij z (h₀ hz₀) (h₁ hz₁)⟩

end ZhanLongest
