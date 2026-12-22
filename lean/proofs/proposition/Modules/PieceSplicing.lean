import WeightedPieces

namespace ZhanLongest

/-- Cut a weighted path at any vertex in its interior. -/
theorem split_edgeRun {V : Type} {R : V → V → ℤ → Prop} (a x b : V)
    (left right : List V) (ws : List ℤ)
    (h : EdgeRun R a (left ++ x :: (right ++ [b])) ws) :
    ∃ u v : List ℤ, ws = u ++ v ∧
      EdgeRun R a (left ++ [x]) u ∧ EdgeRun R x (right ++ [b]) v := by
  induction left generalizing a ws with
  | nil =>
    cases ws with
    | nil => exact h.elim
    | cons w ws => exact ⟨[w],ws,rfl,⟨h.1,trivial⟩,h.2⟩
  | cons z left ih =>
    cases ws with
    | nil => exact h.elim
    | cons w ws =>
      obtain ⟨u,v,he,hu,hv⟩ := ih z ws h.2
      exact ⟨w::u,v,by simp [he],⟨h.1,hu⟩,hv⟩

theorem weighted_piece_split {V : Type} {R : V → V → ℤ → Prop} {a b x : V}
    {p : ExchangePiece V} (hp : exchangePath R a b p) (hx : x ∈ p.interior) :
    ∃ (u v : ExchangePiece V),
      p.interior = u.interior ++ x :: v.interior ∧
      p.weights = u.weights ++ v.weights ∧
      exchangePath R a x u ∧ exchangePath R x b v := by
  obtain ⟨left,right,he⟩ := List.append_of_mem hx
  have hs : p.interior = left ++ x :: right := he
  have hr := (edgeRun_iff R a _ _).mpr hp.2
  rw [hs] at hr
  have hr' : EdgeRun R a (left ++ x :: (right ++ [b])) p.weights := by
    simpa only [List.append_assoc,List.cons_append] using hr
  obtain ⟨u,v,hw,hu,hv⟩ := split_edgeRun a x b left right p.weights hr'
  refine ⟨⟨left,u⟩,⟨right,v⟩,hs,hw,⟨?_,(edgeRun_iff _ _ _ _).mp hu⟩,
    ⟨?_,(edgeRun_iff _ _ _ _).mp hv⟩⟩
  · have hn := hp.1
    unfold exchangeVertices at hn ⊢
    rw [hs] at hn
    have hf : (a :: (left ++ x :: right ++ [b])) =
        (a :: (left ++ [x])) ++ (right ++ [b]) := by simp [List.append_assoc,List.cons_append]
    rw [hf,List.nodup_append'] at hn
    exact hn.1
  · have hn := hp.1
    unfold exchangeVertices at hn ⊢
    rw [hs] at hn
    have hf : (a :: (left ++ x :: right ++ [b])) =
        (a :: left) ++ (x :: (right ++ [b])) := by simp [List.append_assoc,List.cons_append]
    rw [hf,List.nodup_append'] at hn
    exact hn.2.1

theorem weighted_piece_append {V : Type} {R : V → V → ℤ → Prop} {a b c : V}
    {p q : ExchangePiece V} (hp : exchangePath R a b p) (hq : exchangePath R b c q)
    (hmeet : exchangeMeetOnly (exchangeVertices a b p) (exchangeVertices b c q) b) :
    exchangePath R a c ⟨p.interior ++ b :: q.interior, p.weights ++ q.weights⟩ := by
  refine ⟨?_,?_⟩
  · have hp' := piece_dropLast_nodup hp
    have hq' := hq.1
    change (a :: (p.interior ++ b :: q.interior ++ [c])).Nodup
    have he : (a :: (p.interior ++ b :: q.interior ++ [c])) =
        (a :: p.interior) ++ exchangeVertices b c q := by
      simp [exchangeVertices,List.append_assoc,List.cons_append]
    rw [he,List.nodup_append']
    refine ⟨hp',hq',?_⟩
    intro z hz hqz
    have heq := hmeet z (piece_prefix_mem (b := b) hz) hqz
    exact piece_last_not_mem_dropLast hp (heq ▸ hz)
  · apply (edgeRun_iff R a _ _).mp
    simpa only [List.append_assoc,List.cons_append] using edgeRun_append a b p.interior (q.interior ++ [c]) p.weights q.weights
      ((edgeRun_iff R a _ _).mpr hp.2) ((edgeRun_iff R b _ _).mpr hq.2)

theorem weighted_piece_vertices_append {V : Type} (a b c : V) (p q : ExchangePiece V) :
    exchangeVertices a c ⟨p.interior ++ b :: q.interior, p.weights ++ q.weights⟩ =
      (a :: p.interior) ++ exchangeVertices b c q := by
  simp [exchangeVertices,List.append_assoc,List.cons_append]

theorem weighted_piece_prefix_sub {V : Type} {a b x : V}
    {p u v : ExchangePiece V} (hs : p.interior = u.interior ++ x :: v.interior) :
    ∀ z ∈ exchangeVertices a x u, z ∈ exchangeVertices a b p := by
  intro z hz
  simp only [exchangeVertices,List.mem_cons,List.mem_append] at hz ⊢
  rw [hs,List.mem_append,List.mem_cons]
  tauto

theorem weighted_piece_suffix_sub {V : Type} {a b x : V}
    {p u v : ExchangePiece V} (hs : p.interior = u.interior ++ x :: v.interior) :
    ∀ z ∈ exchangeVertices x b v, z ∈ exchangeVertices a b p := by
  intro z hz
  simp only [exchangeVertices,List.mem_cons,List.mem_append] at hz ⊢
  rw [hs,List.mem_append,List.mem_cons]
  tauto

end ZhanLongest
