import Target

variable {n : ℕ} {A B C : Set (Fin n)} {E F H : Set (Sym2 (Fin n))}

def GoodBlock (A : Set (Fin n)) (E : Set (Sym2 (Fin n))) : Prop :=
  2 * A.ncard ≤ E.ncard + 3 ∧
  (2 * A.ncard = E.ncard + 3 → TripleBuild A E)

lemma mergeTwo (a : GoodBlock A E) (b : GoodBlock B F)
    (dis : Disjoint E F) (overlapCount : 2 ≤ (A ∩ B).ncard) :
    GoodBlock (A ∪ B) (E ∪ F) := by
  have v := Set.ncard_union_add_ncard_inter A B
  have e := Set.ncard_union_add_ncard_inter E F
  rw [Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty] at e
  obtain ⟨ha,_⟩ := a
  obtain ⟨hb,_⟩ := b
  constructor
  · omega
  · intro h; omega

lemma mergeThree (a : GoodBlock A E) (b : GoodBlock B F) (c : GoodBlock C H)
    (dis : Disjoint E F) (dis' : Disjoint (E ∪ F) H)
    (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (ab : A ∩ B = {x}) (bc : B ∩ C = {y}) (ca : C ∩ A = {z}) :
    GoodBlock (A ∪ B ∪ C) (E ∪ F ∪ H) := by
  have v := Set.ncard_union_add_ncard_inter A B
  have w := Set.ncard_union_add_ncard_inter (A ∪ B) C
  rw [ab,Set.ncard_singleton] at v
  rw [Set.union_inter_distrib_right, Set.inter_comm A C, ca, bc] at w
  have two : (({z} : Set (Fin n)) ∪ {y}).ncard = 2 := by
    simp [yz]
  rw [two] at w
  have e := Set.ncard_union_add_ncard_inter E F
  have f := Set.ncard_union_add_ncard_inter (E ∪ F) H
  rw [Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty] at e
  rw [Set.disjoint_iff_inter_eq_empty.mp dis',Set.ncard_empty] at f
  obtain ⟨ha,ta⟩ := a
  obtain ⟨hb,tb⟩ := b
  obtain ⟨hc,tc⟩ := c
  constructor
  · omega
  · intro h
    exact .join x y z xy yz zx ab bc ca (ta (by omega)) (tb (by omega)) (tc (by omega))

abbrev Chunk (k : ℕ) := Set (Fin k) × Set (Sym2 (Fin k))

structure Cover (G : SimpleGraph (Fin n)) (P : Set (Chunk n)) : Prop where
  good : ∀ a ∈ P, GoodBlock a.1 a.2
  edges : ∀ a ∈ P, a.2 ⊆ G.edgeSet
  sep : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint a.2 b.2
  spans : ∀ x y, G.Adj x y → ∃ a ∈ P, x ∈ a.1 ∧ y ∈ a.1

variable {G : SimpleGraph (Fin n)} {P : Set (Chunk n)}

lemma replaceChunks (h : Cover G P) (Q : Set (Chunk n)) (q : Q ⊆ P)
    (two : 2 ≤ Q.ncard) (d : Chunk n) (g : GoodBlock d.1 d.2)
    (v : ∀ a ∈ Q, a.1 ⊆ d.1)
    (e : ∀ x ∈ d.2, ∃ a ∈ Q, x ∈ a.2) :
    ∃ R, Cover G R ∧ R.ncard < P.ncard := by
  classical
  let R := insert d (P \ Q)
  have sep : ∀ b ∈ P \ Q, Disjoint d.2 b.2 := by
    rintro b ⟨bp,bq⟩
    apply Set.disjoint_left.mpr
    intro x xd xb
    obtain ⟨a,aq,xa⟩ := e x xd
    exact Set.disjoint_left.mp (h.sep a (q aq) b bp (by rintro rfl; contradiction)) xa xb
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_⟩
  · rintro a (rfl | ha)
    · exact g
    · exact h.good a ha.1
  · rintro a (rfl | ha)
    · intro x hx
      obtain ⟨b,bq,xb⟩ := e x hx
      exact h.edges b (q bq) xb
    · exact h.edges a ha.1
  · rintro a (rfl | ha) b (rfl | hb) ne
    · contradiction
    · exact sep b hb
    · exact (sep a ha).symm
    · exact h.sep a ha.1 b hb.1 ne
  · intro x y xy
    obtain ⟨a,ap,ax,ay⟩ := h.spans x y xy
    by_cases aq : a ∈ Q
    · exact ⟨d,.inl rfl,v a aq ax,v a aq ay⟩
    · exact ⟨a,.inr ⟨ap,aq⟩,ax,ay⟩
  · have hle := Set.ncard_insert_le d (P \ Q)
    have he := Set.ncard_sdiff_add_ncard_of_subset q
    unfold R
    omega

def LeastCover (G : SimpleGraph (Fin n)) (P : Set (Chunk n)) :=
  Cover G P ∧ ∀ R, Cover G R → P.ncard ≤ R.ncard

lemma uniquePair (h : LeastCover G P) {a b : Chunk n} (ap : a ∈ P) (bp : b ∈ P)
    {x y : Fin n} (xy : x ≠ y) (ax : x ∈ a.1) (ay : y ∈ a.1)
    (bx : x ∈ b.1) (by' : y ∈ b.1) : a = b := by
  by_contra ne
  have overlapCount : 2 ≤ (a.1 ∩ b.1).ncard := by
    have sub : ({x,y} : Set (Fin n)) ⊆ a.1 ∩ b.1 := by
      rintro z (rfl | rfl)
      · exact ⟨ax,bx⟩
      · exact ⟨ay,by'⟩
    simpa [xy,Ne.symm xy] using Set.ncard_le_ncard sub
  have g := mergeTwo (h.1.good a ap) (h.1.good b bp) (h.1.sep a ap b bp ne) overlapCount
  have q : ({a,b} : Set (Chunk n)) ⊆ P := by
    rintro z (rfl | rfl)
    · exact ap
    · exact bp
  obtain ⟨R,c,lt⟩ := replaceChunks h.1 {a,b} q (by simp [ne])
    (a.1 ∪ b.1,a.2 ∪ b.2) g (by
      rintro z (rfl | rfl)
      · exact Set.subset_union_left
      · exact Set.subset_union_right) (by
      rintro x (hx | hx)
      · exact ⟨a,by simp,hx⟩
      · exact ⟨b,by simp,hx⟩)
  exact (h.2 R c).not_gt lt

lemma exactMeet (h : LeastCover G P) {a b : Chunk n} (ap : a ∈ P) (bp : b ∈ P)
    (ne : a ≠ b) {x : Fin n} (ax : x ∈ a.1) (bx : x ∈ b.1) :
    a.1 ∩ b.1 = {x} := by
  ext y
  constructor
  · rintro ⟨ay,by'⟩
    exact show y = x from by_contra (fun yx => ne (uniquePair h ap bp yx ay ax by' bx))
  · rintro rfl
    exact ⟨ax,bx⟩

lemma triangleInBlock (h : LeastCover G P)
    {a b c : Chunk n} (ap : a ∈ P) (bp : b ∈ P) (cp : c ∈ P)
    {x y z : Fin n} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (ax : x ∈ a.1) (az : z ∈ a.1) (bx : x ∈ b.1) (by' : y ∈ b.1)
    (cy : y ∈ c.1) (cz : z ∈ c.1) : y ∈ a.1 := by
  by_contra bad
  have ab : a ≠ b := by rintro rfl; contradiction
  have ac : a ≠ c := by rintro rfl; contradiction
  have bc : b ≠ c := by
    rintro rfl
    exact ab (uniquePair h ap bp zx az ax cz bx)
  have sep : Disjoint (a.2 ∪ b.2) c.2 := by
    rw [Set.disjoint_union_left]
    exact ⟨h.1.sep a ap c cp ac, h.1.sep b bp c cp bc⟩
  have g := mergeThree (h.1.good a ap) (h.1.good b bp) (h.1.good c cp)
    (h.1.sep a ap b bp ab) sep x y z xy yz zx (exactMeet h ap bp ab ax bx)
    (exactMeet h bp cp bc by' cy) (exactMeet h cp ap ac.symm cz az)
  have q : ({a,b,c} : Set (Chunk n)) ⊆ P := by
    rintro t (rfl | rfl | rfl)
    · exact ap
    · exact bp
    · exact cp
  have two : 2 ≤ ({a,b,c} : Set (Chunk n)).ncard := by
    have sub : ({a,b} : Set (Chunk n)) ⊆ {a,b,c} := by
      rintro t (rfl | rfl) <;> simp
    exact le_trans (by simp [ab]) (Set.ncard_le_ncard sub)
  obtain ⟨R,cov,lt⟩ := replaceChunks h.1 {a,b,c} q two
    (a.1 ∪ b.1 ∪ c.1,a.2 ∪ b.2 ∪ c.2) g (by
      rintro t (rfl | rfl | rfl) u hu
      · exact .inl (.inl hu)
      · exact .inl (.inr hu)
      · exact .inr hu) (by
      rintro e ((he|he)|he)
      · exact ⟨a,by simp,he⟩
      · exact ⟨b,by simp,he⟩
      · exact ⟨c,by simp,he⟩)
  exact (h.2 R cov).not_gt lt

def Spanned (P : Set (Chunk n)) (x y : Fin n) := ∃ a ∈ P, x ∈ a.1 ∧ y ∈ a.1

lemma fillCovered (h : LeastCover G P) {U W : SimpleGraph (Fin n)}
    (hs : ∀ u v, U.Adj u v → Spanned P u v) (hf : fills 4 U W) :
    ∀ u v, W.Adj u v → Spanned P u v := by
  classical
  obtain ⟨x,y,xy,_,add,S,size,hx,hy,cl⟩ := hf
  have card : ((S.erase x).erase y).card = 2 := by
    rw [Finset.card_erase_of_mem (by simp [xy.symm,hy]), Finset.card_erase_of_mem hx,size]
  obtain ⟨s,t,st,eq⟩ := Finset.card_eq_two.mp card
  have sm : s ∈ (S.erase x).erase y := by simp [eq]
  have tm : t ∈ (S.erase x).erase y := by simp [eq]
  simp only [Finset.mem_erase] at sm tm
  have old (i j : Fin n) (m : i ∈ S) (m' : j ∈ S) (ne : i ≠ j)
      (nx : i ≠ x) (ny : i ≠ y) : Spanned P i j := by
    apply hs
    have := (add i j).mp (cl i m j m' ne)
    simp [nx,ny] at this
    exact this
  obtain ⟨a,ap,as',at'⟩ := old s t sm.2.2 tm.2.2 st sm.2.1 sm.1
  have all (u : Fin n) (m : u ∈ S) (su : s ≠ u) (tu : t ≠ u) : u ∈ a.1 := by
    obtain ⟨b,bp,bs,bu⟩ := old s u sm.2.2 m su sm.2.1 sm.1
    obtain ⟨c,cp,ct,cu⟩ := old t u tm.2.2 m tu tm.2.1 tm.1
    exact triangleInBlock h ap bp cp su tu.symm st.symm as' at' bs bu cu ct
  have ax := all x hx sm.2.1 tm.2.1
  have ay := all y hy sm.1 tm.1
  intro i j e
  rcases (add i j).mp e with o | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hs i j o
  · exact ⟨a,ap,ax,ay⟩
  · exact ⟨a,ap,ay,ax⟩

lemma startCover (G : SimpleGraph (Fin n)) : ∃ P, Cover G P := by
  classical
  let P : Set (Chunk n) := {a | ∃ x y, G.Adj x y ∧ a = ({x,y},{s(x,y)})}
  refine ⟨P,⟨?_,?_,?_,?_⟩⟩
  · rintro a ⟨x,y,e,rfl⟩
    change GoodBlock ({x,y} : Set (Fin n)) {s(x,y)}
    exact ⟨by simp [e.ne], fun _ => .edge x y e.ne⟩
  · rintro a ⟨x,y,e,rfl⟩
    exact Set.singleton_subset_iff.mpr e
  · rintro a ⟨x,y,e,rfl⟩ b ⟨u,v,f,rfl⟩ ne
    apply Set.disjoint_left.mpr
    rintro z rfl eq
    change s(x,y) = s(u,v) at eq
    apply ne
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · simp [Set.pair_comm x y, Sym2.eq_swap]
  · intro x y e
    exact ⟨({x,y},{s(x,y)}),⟨x,y,e,rfl⟩,by simp,by simp⟩

lemma chooseCover (G : SimpleGraph (Fin n)) : ∃ P, LeastCover G P := by
  classical
  have ex : ∃ k : ℕ, ∃ P, Cover G P ∧ P.ncard = k := by
    obtain ⟨P,c⟩ := startCover G
    exact ⟨_,P,c,rfl⟩
  obtain ⟨P,c,eq⟩ := Nat.find_spec ex
  exact ⟨P,c,fun R h => eq ▸ Nat.find_min' ex ⟨R,h,rfl⟩⟩

lemma allSpanned (h : LeastCover G P) {H : SimpleGraph (Fin n)}
    (w : Relation.ReflTransGen (fills 4) G H) : ∀ i j, H.Adj i j → Spanned P i j := by
  induction w with
  | refl => exact h.1.spans
  | tail _ step ih => exact fillCovered h ih step

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn G hg
  obtain ⟨P,h⟩ := chooseCover G
  have full := allSpanned h hg.1
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have xy : x ≠ y := by simp [x,y]
  obtain ⟨a,ap,ax,ay⟩ := full x y ((SimpleGraph.top_adj _ _).mpr xy)
  have un : a.1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases xz : x = z
    · exact xz ▸ ax
    by_cases yz : y = z
    · exact yz ▸ ay
    obtain ⟨b,bp,bx,bz⟩ := full x z ((SimpleGraph.top_adj _ _).mpr xz)
    obtain ⟨c,cp,cz,cy⟩ := full z y ((SimpleGraph.top_adj _ _).mpr (Ne.symm yz))
    exact triangleInBlock h ap bp cp xz (Ne.symm yz) xy.symm ax ay bx bz cz cy
  obtain ⟨bound,cert⟩ := h.1.good a ap
  have sub := h.1.edges a ap
  have le := Set.ncard_le_ncard sub
  have num := hg.2
  rw [Fintype.card_fin] at num
  change G.edgeSet.ncard = 2 * n - 3 at num
  have size : a.1.ncard = n := by simp [un]
  have eq : a.2 = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le sub (by omega)
  have result := cert (by omega)
  rw [eq,un] at result
  exact result
