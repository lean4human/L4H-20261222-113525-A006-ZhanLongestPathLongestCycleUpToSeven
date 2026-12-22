import DisjointExchangeGeometry

namespace ZhanLongest

def TrackArm {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (i : Fin (2*t)) (s : Fin t) (x : V) (P : ExchangePiece V) : Prop :=
  exchangePath G (X.site s) x P ∧ x ∈ TrackInterior X i ∧
    ∀ z ∈ P.interior, z ∈ TrackInterior X i

theorem TrackArm.vertices {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    {i : Fin (2*t)} {s : Fin t} {x z : V} {P : ExchangePiece V}
    (hP : TrackArm X i s x P) (hz : z ∈ exchangeVertices (X.site s) x P) :
    z = X.site s ∨ z ∈ TrackInterior X i := by
  rcases ExchangePiece.mem_vertices_iff.mp hz with h | rfl | h
  · exact Or.inl h
  · exact Or.inr hP.2.1
  · exact Or.inr (hP.2.2 _ h)

theorem arms_of_track {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    (i : Fin (2*t)) {a b : Fin t} (he : unorderedEnds a b = ends i)
    {x : V} (hx : x ∈ TrackInterior X i) :
    ∃ A B : ExchangePiece V, TrackArm X i a x A ∧ TrackArm X i b x B ∧
      A.weights.sum + B.weights.sum = (X.piece i).weights.sum := by
  obtain ⟨I,hI,hm,hw,_⟩ := X.oriented hsymm i he
  obtain ⟨A,F,hs,hws,hA,hF⟩ := weighted_piece_split hI ((hm x).mpr hx)
  let B : ExchangePiece V := ⟨F.interior.reverse,F.weights.reverse⟩
  refine ⟨A,B,⟨hA,hx,?_⟩,⟨reverse_piece_path hsymm _ _ _ hF,hx,?_⟩,?_⟩
  · intro z hz
    apply (hm z).mp
    rw [hs]
    exact List.mem_append_left _ hz
  · intro z hz
    apply (hm z).mp
    rw [hs]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz))
  · simpa [B,hws,List.sum_append] using hw

private theorem arm_meets_route {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    {i : Fin (2*t)} {a b s : Fin t} {x : V} {P R : ExchangePiece V}
    {labels : List (Fin (2*t))} (hP : TrackArm X i s x P)
    (hR : InteriorSupported X labels R) (hi : i ∉ labels) :
    exchangeMeetOnly (exchangeVertices (X.site s) x P)
      (exchangeVertices (X.site a) (X.site b) R) (X.site s) := by
  intro z hzp hzr
  rcases hP.vertices hzp with h | hz
  · exact h
  rcases ExchangePiece.mem_vertices_iff.mp hzr with rfl | rfl | hzr
  · exact (X.avoids_sites i a hz).elim
  · exact (X.avoids_sites i b hz).elim
  · rcases hR z hzr with ⟨s',he⟩ | ⟨k,hk,hzk⟩
    · exact (X.avoids_sites i s' (he ▸ hz)).elim
    · exact (X.disjoint_interiors i k (fun e => hi (e ▸ hk)) hz hzk).elim

private theorem disjoint_arms {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    {i j : Fin (2*t)} (hij : i ≠ j) {a b : Fin t} (hab : a ≠ b)
    {x y : V} {A B : ExchangePiece V} (hA : TrackArm X i a x A)
    (hB : TrackArm X j b y B) :
    (exchangeVertices (X.site a) x A).Disjoint (exchangeVertices (X.site b) y B) := by
  intro z hzA hzB
  rcases hA.vertices hzA with h | hi <;> rcases hB.vertices hzB with h' | hj
  · exact hab (X.site_inj (h.symm.trans h'))
  · exact X.avoids_sites j a (h ▸ hj)
  · exact X.avoids_sites i b (h' ▸ hi)
  · exact X.disjoint_interiors i j hij hi hj

private theorem route_disjoint_connector {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    {i j : Fin (2*t)} {a b : Fin t} {x y : V}
    {R Q : ExchangePiece V} {labels : List (Fin (2*t))}
    (hR : InteriorSupported X labels R) (hi : i ∉ labels) (hj : j ∉ labels)
    (hx : x ∈ TrackInterior X i) (hy : y ∈ TrackInterior X j)
    (hsite : AvoidsSites X Q)
    (hclear : ∀ k ∈ labels, ∀ z ∈ Q.interior, z ∉ TrackInterior X k) :
    (exchangeVertices (X.site a) (X.site b) R).Disjoint (exchangeVertices x y Q) := by
  intro z hzr hzq
  have no_track (k : Fin (2*t)) (hk : k ∉ labels) (hz : z ∈ TrackInterior X k) : False := by
    rcases ExchangePiece.mem_vertices_iff.mp hzr with rfl | rfl | hzr
    · exact X.avoids_sites k a hz
    · exact X.avoids_sites k b hz
    · rcases hR _ hzr with ⟨s,he⟩ | ⟨l,hl,hzl⟩
      · exact X.avoids_sites k s (he ▸ hz)
      · exact X.disjoint_interiors k l (fun e => hk (e ▸ hl)) hz hzl
  rcases ExchangePiece.mem_vertices_iff.mp hzq with rfl | rfl | hzq
  · exact no_track i hi hx
  · exact no_track j hj hy
  · rcases ExchangePiece.mem_vertices_iff.mp hzr with rfl | rfl | hzr
    · exact hsite _ hzq a rfl
    · exact hsite _ hzq b rfl
    · rcases hR _ hzr with ⟨s,he⟩ | ⟨k,hk,hzk⟩
      · exact hsite _ hzq s he
      · exact hclear k hk _ hzq hzk

private theorem arm_meets_connector {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    {i j : Fin (2*t)} (hij : i ≠ j) {a : Fin t} {x y : V}
    {A Q : ExchangePiece V} (hA : TrackArm X i a x A) (hy : y ∈ TrackInterior X j)
    (hsite : AvoidsSites X Q) (hclear : ∀ z ∈ Q.interior, z ∉ TrackInterior X i) :
    exchangeMeetOnly (exchangeVertices (X.site a) x A) (exchangeVertices x y Q) x := by
  intro z hza hzq
  rcases ExchangePiece.mem_vertices_iff.mp hzq with rfl | rfl | hzq
  · rfl
  · rcases hA.vertices hza with he | hi
    · exact (X.avoids_sites j a (he ▸ hy)).elim
    · exact (X.disjoint_interiors i j hij hi hy).elim
  · rcases hA.vertices hza with he | hi
    · exact (hsite z hzq a he.symm).elim
    · exact (hclear z hzq hi).elim

theorem disjoint_splice_weight {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} {X : TrackGeometry G ends}
    (hsymm : ∀ a b w, G a b w → G b a w)
    {c : ℤ} (hbound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
      vs.dropLast.Nodup → exchangeEdgeChain G vs ws → ws.sum ≤ c)
    {i j : Fin (2*t)} (hij : i ≠ j) {a b : Fin t} (hab : a ≠ b)
    {x y : V} {A B R Q : ExchangePiece V} {labels : List (Fin (2*t))}
    (hA : TrackArm X i a x A) (hB : TrackArm X j b y B)
    (hR : exchangePath G (X.site a) (X.site b) R) (hRs : InteriorSupported X labels R)
    (hQ : exchangePath G x y Q) (hi : i ∉ labels) (hj : j ∉ labels)
    (hsite : AvoidsSites X Q)
    (hclear : ∀ k ∈ labels, ∀ z ∈ Q.interior, z ∉ TrackInterior X k)
    (hclearI : ∀ z ∈ Q.interior, z ∉ TrackInterior X i)
    (hclearJ : ∀ z ∈ Q.interior, z ∉ TrackInterior X j) :
    A.weights.sum + R.weights.sum + B.weights.sum + Q.weights.sum ≤ c := by
  let Ar : ExchangePiece V := ⟨A.interior.reverse,A.weights.reverse⟩
  let Qr : ExchangePiece V := ⟨Q.interior.reverse,Q.weights.reverse⟩
  let RB : ExchangePiece V := ⟨R.interior ++ X.site b :: B.interior,R.weights ++ B.weights⟩
  have hAr : exchangePath G x (X.site a) Ar := reverse_piece_path hsymm _ _ _ hA.1
  have hQr : exchangePath G y x Qr := reverse_piece_path hsymm _ _ _ hQ
  have hRB : exchangePath G (X.site a) y RB :=
    weighted_piece_append hR hB.1 (fun z hzR hzB => arm_meets_route hB hRs hj z hzB hzR)
  have memAr (z : V) :
      z ∈ exchangeVertices x (X.site a) Ar ↔ z ∈ exchangeVertices (X.site a) x A := by
    rw [show exchangeVertices x (X.site a) Ar = (exchangeVertices (X.site a) x A).reverse
      from piece_vertices_reverse _ _ _,List.mem_reverse]
  have memQr (z : V) :
      z ∈ exchangeVertices y x Qr ↔ z ∈ exchangeVertices x y Q := by
    rw [show exchangeVertices y x Qr = (exchangeVertices x y Q).reverse
      from piece_vertices_reverse _ _ _,List.mem_reverse]
  have memRB (z : V) (hz : z ∈ exchangeVertices (X.site a) y RB) :
      z ∈ exchangeVertices (X.site a) (X.site b) R ∨ z ∈ exchangeVertices (X.site b) y B := by
    rw [show exchangeVertices (X.site a) y RB =
      (X.site a :: R.interior) ++ exchangeVertices (X.site b) y B
      from weighted_piece_vertices_append _ _ _ _ _] at hz
    exact (List.mem_append.mp hz).imp piece_prefix_mem id
  have hfirst : exchangeMeetOnly (exchangeVertices x (X.site a) Ar)
      (exchangeVertices (X.site a) y RB) (X.site a) := by
    intro z hza hzr
    have hza' := (memAr z).mp hza
    rcases memRB z hzr with hz | hz
    · exact arm_meets_route hA hRs hi z hza' hz
    · exact (disjoint_arms hij hab hA hB hza' hz).elim
  have hsecond : exchangeMeetOnly (exchangeVertices (X.site a) y RB)
      (exchangeVertices y x Qr) y := by
    intro z hzr hzq
    rcases memRB z hzr with hz | hz
    · exact (route_disjoint_connector hRs hi hj hA.2.1 hB.2.1 hsite hclear hz ((memQr z).mp hzq)).elim
    · exact arm_meets_connector hij.symm hB hA.2.1
        (fun w hw => hsite w (List.mem_reverse.mp hw))
        (fun w hw => hclearJ w (List.mem_reverse.mp hw)) z hz hzq
  have hthird : exchangeMeetOnly (exchangeVertices x (X.site a) Ar)
      (exchangeVertices y x Qr) x := fun z hza hzq =>
    arm_meets_connector hij hA hB.2.1 hsite hclearI z ((memAr z).mp hza) ((memQr z).mp hzq)
  have D := exchange_three_pieces _ _ _ Ar RB Qr hAr hRB hQr hfirst hsecond hthird
  have hd := hbound _ _ (by have := D.1; omega) D.2.1 D.2.2.1 D.2.2.2
  simpa [Ar,RB,Qr,List.sum_append,add_assoc] using hd

end ZhanLongest
