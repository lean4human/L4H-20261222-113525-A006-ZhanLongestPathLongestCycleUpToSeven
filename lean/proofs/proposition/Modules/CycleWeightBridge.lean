import WeightedPieces
import LengthBounds

open SimpleGraph

namespace ZhanLongest

def closingRelation {V : Type} (G : SimpleGraph V) (a b : V) (closeWeight : ℤ)
    (x y : V) (w : ℤ) : Prop :=
  (G.Adj x y ∧ w = 1) ∨ ((x = a ∧ y = b ∨ x = b ∧ y = a) ∧ w = closeWeight)

theorem closingRelation_symm {V : Type} {G : SimpleGraph V} {a b : V} {w : ℤ} :
    ∀ x y n, closingRelation G a b w x y n → closingRelation G a b w y x n := by
  intro x y n h
  rcases h with ⟨h,e⟩ | ⟨h,e⟩
  · exact Or.inl ⟨h.symm,e⟩
  · exact Or.inr ⟨h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩),e⟩

private theorem cyclicWeightBound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) (hP : IsDetour P) (hC : IsCummerbund C)
    (p : Fin m → V) (w : Fin m → ℤ) (hinj : Function.Injective p)
    (h : ∀ i, closingRelation G a b ((C.length : ℤ) - P.length) (p i) (p (i+1)) (w i))
    (hp : C.length - 1 ≤ P.length) :
    (∑ i, w i) ≤ (C.length : ℤ) := by
  have hlen := hC.1.three_le_length
  have hsmall (i : Fin m) : w i ≤ 1 := by
    rcases h i with h | h <;> omega
  by_cases hm2 : m = 2
  · have hu : (∑ i : Fin m, (1 : ℤ)) = (m : ℤ) := by simp
    have hw := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hsmall i)
    rw [hu] at hw
    omega
  have hm3 : 3 ≤ m := by omega
  have hnext (i : Fin m) : ((i+1 : Fin m).val) = (i.val+1)%m := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hnoDup (i j : Fin m) (he : p i = p j ∧ p (i+1) = p (j+1) ∨
      p i = p (j+1) ∧ p (i+1) = p j) : i = j := by
    rcases he with ⟨e,_⟩ | ⟨e,f⟩
    · exact hinj e
    · have e' := hinj e
      have f' := hinj f
      have hzero : (1 : Fin m) + 1 = 0 := by
        have hh : j + 0 = j + (1+1) := by
          rw [← add_assoc, ← e', f',add_zero]
        exact (add_left_cancel hh).symm
      have hh := congrArg Fin.val hzero
      rw [hnext] at hh
      simp [Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt (show 2 < m by omega)] at hh
  by_cases hadj : ∀ i, G.Adj (p i) (p (i+1))
  · let xs := List.ofFn p
    let ys := xs ++ [p 0]
    have hys : ys ≠ [] := by simp [ys]
    have hn : 0 < xs.length := by simp [xs]; omega
    have hxs : xs ≠ [] := List.ne_nil_of_length_pos hn
    have hfirst : ys.head hys = p 0 := by
      rw [show ys.head hys = xs.head hxs by simp [ys, List.head_append_of_ne_nil hxs],
        List.head_eq_getElem_zero]
      simp [xs]
    have hlast : ys.getLast hys = p 0 := by simp [ys]
    have hchain : ys.IsChain G.Adj := by
      unfold ys
      apply List.IsChain.append
      · apply List.isChain_ofFn.mpr
        intro j hj
        have he : (⟨j, by omega⟩ : Fin m) + 1 = ⟨j+1,hj⟩ := by
          apply Fin.ext
          rw [hnext,Nat.mod_eq_of_lt hj]
        simpa only [he] using hadj ⟨j,by omega⟩
      · simp
      · intro x hx y hy
        have hy' : y = p 0 := by simpa [eq_comm] using hy
        have hx' : x = p ⟨m-1,by omega⟩ := by
          have he : xs.getLast? = some (p ⟨m-1,by omega⟩) := by
            rw [List.getLast?_eq_getElem?]
            simp [xs, show m-1 < m by omega]
          rw [he] at hx
          simpa [eq_comm] using hx
        have he : (⟨m-1,by omega⟩ : Fin m) + 1 = 0 := by
          apply Fin.ext
          rw [hnext]
          simp [show m-1+1=m by omega]
        rw [hx',hy',← he]
        exact hadj _
    let D := (Walk.ofSupport ys hys hchain).copy hfirst hlast
    have hs : D.support = ys := by simp [D]
    have hDlen : D.length = m := by
      have hh := Walk.length_support D
      rw [hs] at hh
      simpa [ys,xs] using hh.symm
    have hpath : D.dropLast.IsPath := by
      apply Walk.IsPath.mk'
      rw [Walk.support_dropLast (by rw [Walk.not_nil_iff_lt_length,hDlen]; omega),hs]
      simpa [ys,xs] using List.nodup_ofFn_ofInjective hinj
    have hD := Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hpath,by omega⟩
    have hDC := hC.2 _ D hD
    have hw := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hsmall i)
    simp at hw
    omega
  · push Not at hadj
    obtain ⟨j,hj⟩ := hadj
    have hcut : (p j = a ∧ p (j+1) = b ∨ p j = b ∧ p (j+1) = a) ∧
        w j = (C.length : ℤ) - P.length := (h j).resolve_left (fun h => hj h.1)
    have hother (i : Fin m) (hij : i ≠ j) : G.Adj (p i) (p (i+1)) := by
      rcases h i with h | h
      · exact h.1
      · exfalso
        apply hij
        apply hnoDup
        rcases h.1 with h | h <;> rcases hcut.1 with hj' | hj'
        · exact Or.inl ⟨h.1.trans hj'.1.symm,h.2.trans hj'.2.symm⟩
        · exact Or.inr ⟨h.1.trans hj'.2.symm,h.2.trans hj'.1.symm⟩
        · exact Or.inr ⟨h.1.trans hj'.2.symm,h.2.trans hj'.1.symm⟩
        · exact Or.inl ⟨h.1.trans hj'.1.symm,h.2.trans hj'.2.symm⟩
    let shift (i : Fin m) := (j+1)+i
    let word := List.ofFn (p ∘ shift)
    have hword : word ≠ [] := by intro he; have := congrArg List.length he; simp [word,NeZero.ne m] at this
    have hchain : word.IsChain G.Adj := by
      apply List.isChain_ofFn.mpr
      intro i hi
      have hs : shift ⟨i,by omega⟩ + 1 = shift ⟨i+1,hi⟩ := by
        have he : (⟨i,by omega⟩ : Fin m) + 1 = ⟨i+1,hi⟩ := by
          apply Fin.ext
          rw [hnext,Nat.mod_eq_of_lt hi]
        simpa only [shift,add_assoc] using congrArg (fun x => (j+1)+x) he
      change G.Adj (p (shift ⟨i,by omega⟩)) (p (shift ⟨i+1,hi⟩))
      rw [← hs]
      apply hother
      intro he
      have hzero : (1 : Fin m) + ⟨i,by omega⟩ = 0 := by
        apply add_left_cancel (a := j)
        simpa only [shift, add_assoc,add_zero] using he
      have hz : (⟨i+1,hi⟩ : Fin m) = 0 := by
        rw [add_comm] at hzero
        have heq : (⟨i,by omega⟩ : Fin m) + 1 = ⟨i+1,hi⟩ := by
          apply Fin.ext
          rw [hnext,Nat.mod_eq_of_lt hi]
        rw [heq] at hzero
        exact hzero
      have hv := congrArg Fin.val hz
      simp at hv
    let W := Walk.ofSupport word hword hchain
    have hw : W.IsPath := by
      apply Walk.IsPath.mk'
      rw [Walk.support_ofSupport]
      exact List.nodup_ofFn_ofInjective (hinj.comp (add_right_injective _))
    have hWlen : W.length + 1 = m := by
      rw [← Walk.length_support, Walk.support_ofSupport, List.length_ofFn]
    have hmax := hP.2 _ _ W hw
    have husum : (∑ i ∈ (Finset.univ : Finset (Fin m)).erase j, w i) ≤ (m : ℤ) - 1 := by
      calc
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)).erase j, (1 : ℤ) :=
          Finset.sum_le_sum (fun i _ => hsmall i)
        _ = _ := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub (show 1 ≤ m by omega)]
    have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) w (Finset.mem_univ j)
    rw [← hs,hcut.2]
    omega

private theorem edgeRun_get {V : Type} {R : V → V → ℤ → Prop} {a : V}
    {xs : List V} {ws : List ℤ} (h : EdgeRun R a xs ws) :
    ∀ i (hi : i < ws.length) (ha : i < (a::xs).length) (hb : i+1 < (a::xs).length),
      R (a::xs)[i] (a::xs)[i+1] ws[i] := by
  induction xs generalizing a ws with
  | nil =>
    cases ws with
    | nil => simp
    | cons => exact h.elim
  | cons b xs ih =>
    cases ws with
    | nil => exact h.elim
    | cons w ws =>
      intro i hi ha hb
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi) (by simpa using ha) (by simpa using hb)

private theorem edgeChain_get {V : Type} {R : V → V → ℤ → Prop}
    {vs : List V} {ws : List ℤ} (h : exchangeEdgeChain R vs ws)
    (i : ℕ) (hi : i < ws.length) (ha : i < vs.length) (hb : i+1 < vs.length) :
    R vs[i] vs[i+1] ws[i] := by
  cases vs with
  | nil => simp at ha
  | cons x xs => exact edgeRun_get ((edgeRun_iff _ _ _ _).mpr h) i hi ha hb

theorem closing_cycle_weight {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    (hP : IsDetour P) (hC : IsCummerbund C) (hp : C.length - 1 ≤ P.length)
    (vs : List V) (ws : List ℤ) (hmin : 2 ≤ ws.length) (hclosed : vs.head? = vs.getLast?)
    (hnodup : vs.dropLast.Nodup)
    (hchain : exchangeEdgeChain (closingRelation G a b ((C.length : ℤ)-P.length)) vs ws) :
    ws.sum ≤ (C.length : ℤ) := by
  have hlen := hchain.1
  let m := ws.length
  have hml : 2 ≤ m := hmin
  let : NeZero m := ⟨by omega⟩
  have hn : vs.dropLast.length = m := by rw [List.length_dropLast, ← hlen]; omega
  let p (i : Fin m) : V := vs.dropLast[i.val]'(by rw [hn]; exact i.isLt)
  let w (i : Fin m) : ℤ := ws[i.val]'i.isLt
  have hinj : Function.Injective p := by
    intro i j h
    apply Fin.ext
    exact hnodup.eq_of_getElem_eq (by rw [hn]; exact i.isLt) (by rw [hn]; exact j.isLt) h
  have hpget (i : Fin m) : p i = vs[i.val]'(by omega) := by
    simp [p,List.getElem_dropLast]
  have hfirst : vs[0]'(by omega) = vs[vs.length-1]'(by omega) := by
    have he₁ : vs.head? = some (vs[0]'(by omega)) := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    have he₂ : vs.getLast? = some (vs[vs.length-1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    rw [he₁,he₂,Option.some.injEq] at hclosed
    exact hclosed
  have hlocal (i : Fin m) :
      closingRelation G a b ((C.length : ℤ)-P.length)
        (vs[i.val]'(by omega)) (vs[i.val+1]'(by omega)) (w i) := by
    exact edgeChain_get hchain i.val i.isLt (by omega) (by omega)
  have hstep (i : Fin m) :
      closingRelation G a b ((C.length : ℤ)-P.length) (p i) (p (i+1)) (w i) := by
    have he : ((i+1 : Fin m).val) = (i.val+1)%m := by
      simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < m by omega)]
    rw [hpget,hpget]
    by_cases h : i.val+1 < m
    · rw [Nat.mod_eq_of_lt h] at he
      have hx : vs[(i+1 : Fin m).val]'(by omega) = vs[i.val+1]'(by omega) := by
        congr 1
      rw [hx]
      exact hlocal i
    · have hm : i.val+1 = m := by omega
      have hlast : i.val+1 = vs.length-1 := by omega
      rw [hm,Nat.mod_self] at he
      have hx : vs[(i+1 : Fin m).val]'(by omega) = vs[i.val+1]'(by omega) := by
        calc
          _ = vs[0]'(by omega) := by congr 1
          _ = vs[vs.length-1]'(by omega) := hfirst
          _ = _ := by congr 1; exact hlast.symm
      rw [hx]
      exact hlocal i
  have hb := cyclicWeightBound hml hP hC p w hinj hstep hp
  rw [← List.sum_ofFn] at hb
  have hw : List.ofFn w = ws := by
    apply List.ext_getElem
    · simp [m]
    · intro i h₁ h₂
      simp [w]
  rwa [hw] at hb

end ZhanLongest
