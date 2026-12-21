module

public import R25.Tables

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
def Piece (S : Finset D) : Prop := ∀ x ∈ S, ∀ y ∈ S, x+y ∉ letters
def Cover (S : Finset D) (s : Shape) : Prop := ∃ z : D, ∀ x ∈ S, x+z ∈ shape s
def Plane (S : Finset D) : Prop := ∃ p : Shape, p.val < 10 ∧ Cover S p
def Star (S : Finset D) : Prop := Cover S 15
variable {S A B C T : Finset D}

theorem normalizePiece (h : Piece S) (hz : 0 ∈ S) :
    (Plane S ∨ Star S) ∧ (S.card ≤ 3 → Plane S ∧ Star S) := by
  have no (x) (hx : x ∈ S) : x ∉ letters := by simpa using h x hx 0 hz
  have few (a) (ha : a ∈ S) (hh : ∀ x ∈ S, x = 0 ∨ x = a) : Plane S ∧ Star S := by
    obtain ⟨p,hp,h0,h1,i,hi,h2⟩ := oneMore a (no a ha)
    refine ⟨⟨p,hp,0,?_⟩,q i,?_⟩
    · intro x hx
      rcases hh x hx with rfl|rfl <;> simp_all only [add_zero]
    · intro x hx
      rcases hh x hx with rfl|rfl
      · rw [zero_add]; exact hi
      · exact h2
  by_cases k : ∃ a ∈ S, a ≠ 0
  case neg =>
    push Not at k
    have e := few 0 hz fun x hx => Or.inl (k x hx)
    exact ⟨.inl e.1,fun _ => e⟩
  obtain ⟨a,ha,an⟩ := k
  by_cases l : ∃ b ∈ S, b ≠ 0 ∧ a ≠ b
  case neg =>
    push Not at l
    have e := few a ha fun x hx => or_iff_not_imp_left.mpr fun hn => (l x hx hn).symm
    exact ⟨.inl e.1,fun _ => e⟩
  obtain ⟨b,hb,bn,ab⟩ := l
  obtain ⟨p,hp,h0,h1,h2,pl,i,st⟩ :=
    extendPair a b an bn ab (no _ ha) (no _ hb) (h a ha b hb)
  have little (hc : S.card ≤ 3) : Plane S ∧ Star S := by
    have e : S = {0,a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
      · simpa [Ne.symm an,Ne.symm bn,ab]
    refine ⟨⟨p,hp,0,?_⟩,q i,?_⟩
    · intro x hx
      rw [add_zero]
      rw [e] at hx
      simp at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · intro x hx
      apply st x (no x hx) (h x hx a ha) (h x hx b hb)
      rw [e] at hx
      simp at hx
      rcases hx with rfl|rfl|rfl <;> simp [eq_comm, sum_zero,ab,an,bn]
  refine ⟨?_,little⟩
  by_cases he : a+b ∈ S
  · exact .inl ⟨p,hp,0,fun x hx => by
      rw [add_zero]; exact pl x (no x hx) (h x hx a ha) (h x hx b hb) (h x hx _ he)⟩
  · exact .inr ⟨q i,fun x hx => st x (no x hx) (h x hx a ha) (h x hx b hb)
      (by rintro rfl; contradiction)⟩

theorem Piece.classify (h : Piece S) :
    (Plane S ∨ Star S) ∧ (S.card ≤ 3 → Plane S ∧ Star S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · have l (s) : Cover ∅ s := ⟨0,by simp⟩
    exact ⟨.inr (l _),fun _ => ⟨⟨0,by decide,l _⟩,l _⟩⟩
  let U := S.image (fun x => x+y)
  have hu : Piece U := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    rw [add_add_add_comm,twice,add_zero]
    exact h _ hx _ hz
  have liftC {s} : Cover U s → Cover S s := by
    rintro ⟨z,hz⟩
    exact ⟨y+z,fun x hx => by rw [← add_assoc]; exact hz _ (mem_image_of_mem _ hx)⟩
  have liftP : Plane U → Plane S := fun ⟨s,hs,c⟩ => ⟨s,hs,liftC c⟩
  obtain ⟨k,l⟩ := normalizePiece hu (mem_image.mpr ⟨y,hy,twice _⟩)
  exact ⟨k.imp liftP liftC,fun hc => (l (card_image_le.trans hc)).imp liftP liftC⟩

theorem Piece.size (h : Piece S) : S.card ≤ 5 := by
  have l (s) (hc : Cover S s) : S.card ≤ 5 := by
    obtain ⟨z,hz⟩ := hc
    exact (card_le_card_of_injOn (fun x => x+z) hz (fun _ _ _ _ e => add_right_cancel e)).trans
      (hasSize _)
  rcases h.classify.1 with ⟨s,_,k⟩|k
  · exact l s k
  · exact l 15 k

theorem Star.drop (h : Star S) (hc : S.card ≤ 4) :
    ∃ s : Shape, s.val < 15 ∧ Cover S s := by
  obtain ⟨z,hz⟩ := h
  have t : ¬ letters ⊆ S.image (fun x => x+z) := by
    intro e
    have := (card_le_card e).trans card_image_le
    rw [lettersCard] at this
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp t
  obtain ⟨s,_,hs,k⟩ := eraseLetter y hy
  exact ⟨s,hs,z,fun x hx => k _ (hz _ hx) fun e => hn (mem_image.mpr ⟨x,hx,e⟩)⟩


def Miss (f : Edge) (S : Finset D) (y : E) : Prop := ∀ x ∈ S, pr f x ≠ y
def Wins (A B C T : Finset D) : Prop := ∃ f a b c t,
  Miss f A a ∧ Miss f B b ∧ Miss f C c ∧ Miss f T t ∧ a+b+c+t = 0

theorem Wins.ab (h : Wins A B C T) : Wins B A C T := by
  obtain ⟨f,a,b,c,t,ha,hb,hc,ht,e⟩ := h
  exact ⟨f,b,a,c,t,hb,ha,hc,ht,by rw [add_comm b a,e]⟩

theorem Wins.bc (h : Wins A B C T) : Wins A C B T := by
  obtain ⟨f,a,b,c,t,ha,hb,hc,ht,e⟩ := h
  exact ⟨f,a,c,b,t,ha,hc,hb,ht,by rw [add_right_comm a c,e]⟩

theorem Wins.cd (h : Wins A B C T) : Wins A B T C := by
  obtain ⟨f,a,b,c,t,ha,hb,hc,ht,e⟩ := h
  exact ⟨f,a,b,t,c,ha,hb,ht,hc,by rw [add_right_comm _ t,e]⟩

theorem off {f s y z} (h : ∀ x ∈ S, x+z ∈ shape s) (m : missing f s y = true) :
    Miss f S (y + pr f z) := by
  intro x hx e
  have l := (mask_ok f s).1 _ (h x hx)
  rw [prAdd,e,add_assoc,twice,add_zero,m] at l
  contradiction

theorem Cover.anyMiss {f s} (h : Cover S s) (m : mask f s ≠ 0) : ∃ y, Miss f S y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨y,hy⟩ := (mask_ok f s).2 m
  exact ⟨_,off hz hy⟩

theorem Star.miss (h : Star S) (f) : ∃ y, Miss f S y :=
  Cover.anyMiss h (starMiss f 15 (by decide))

theorem winRich {p s f} (ha : Cover A p) (hb : Cover B s)
    (k : rich (mask f p) (mask f s) = true)
    (hc : ∃ c, Miss f C c) (ht : ∃ t, Miss f T t) : Wins A B C T := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨t,ht⟩ := ht
  obtain ⟨x,hx,hy⟩ := richOK ⟨_,maskBound f p⟩ ⟨_,maskBound f s⟩ k (pr f a+pr f b+c+t)
  refine ⟨f,_,_,c,t,off ha (y := x) hx,off hb (y := pr f a+pr f b+c+t+x) hy,hc,ht,?_⟩
  rw [show x + pr f a + (pr f a + pr f b + c + t + x + pr f b) + c + t =
    (x+x) + (pr f a+pr f a) + (pr f b+pr f b) + (c+c) + (t+t) by abel]
  simp

theorem winTwo (ha : Plane A) (hb : ∃ s : Shape, s.val < 15 ∧ Cover B s)
    (hc : Star C) (ht : Star T) : Wins A B C T := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨s,hs,hb⟩ := hb
  obtain ⟨f,k⟩ := pairChoice p s hp hs
  exact winRich ha hb k (hc.miss f) (ht.miss f)

theorem winThree (ha : Plane A) (hb : Plane B) (hc : Plane C) (ht : Star T) :
    Wins A B C T := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨s,hs,hb⟩ := hb
  obtain ⟨r,hr,hc⟩ := hc
  obtain ⟨f,h⟩ := tripleChoice p s r hp hs hr
  rcases h with ⟨k,l⟩|⟨k,l⟩|⟨k,l⟩
  · exact winRich ha hb k (hc.anyMiss l) (ht.miss f)
  · exact (winRich ha hc k (hb.anyMiss l) (ht.miss f)).bc
  · exact (winRich hb hc k (ha.anyMiss l) (ht.miss f)).bc.ab

/-- A small piece permits both types of enlargement. Use it to obtain
two or three planes, or pair a plane with a circuit missing a letter. -/
theorem winSmall (ha : Piece A) (hb : Piece B) (hc : Piece C) (ht : Piece T)
    (lo : A.card ≤ 3) (l : A.card+B.card+C.card+T.card < 16) : Wins A B C T := by
  obtain ⟨pa,sa⟩ := ha.classify.2 lo
  have two {X Y Z} (px : Plane X) (sy : Star Y) (sz : Star Z) : Wins A X Y Z := by
    obtain ⟨s,hs,h⟩ := px
    exact winTwo pa ⟨s,by omega,h⟩ sy sz
  rcases hb.classify.1 with b|b <;> rcases hc.classify.1 with c|c <;>
    rcases ht.classify.1 with t|t
  · exact (winThree b c t sa).cd.bc.ab
  · exact winThree pa b c t
  · exact (winThree pa b t c).cd
  · exact two b c t
  · exact (winThree pa c t b).cd.bc
  · exact (two c b t).bc
  · exact (two t b c).bc.cd
  · by_cases u : B.card ≤ 4
    · exact winTwo pa (b.drop u) c t
    by_cases v : C.card ≤ 4
    · exact (winTwo pa (c.drop v) b t).bc
    by_cases w : T.card ≤ 4
    · exact (winTwo pa (t.drop w) b c).bc.cd
    have e : A = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨x,hx⟩ := b.miss 0
    obtain ⟨y,hy⟩ := c.miss 0
    obtain ⟨z,hz⟩ := t.miss 0
    exact ⟨0,x+y+z,x,y,z,by simp [Miss,e],hx,hy,hz,by
      rw [add_right_comm (x+y) z x, add_right_comm (x+y+x) z y]
      simp [add_right_comm x y x]⟩

theorem fourPiece (ha : Piece A) (hb : Piece B) (hc : Piece C) (ht : Piece T)
    (l : A.card+B.card+C.card+T.card < 16) : Wins A B C T := by
  by_cases u : A.card ≤ 3
  · exact winSmall ha hb hc ht u l
  by_cases v : B.card ≤ 3
  · exact (winSmall hb ha hc ht v (by omega)).ab
  by_cases w : C.card ≤ 3
  · exact (winSmall hc ha hb ht w (by omega)).ab.bc
  exact (winSmall ht ha hb hc (by omega) (by omega)).ab.bc.cd

end R25

#print axioms R25.normalizePiece
#print axioms R25.Piece.classify
#print axioms R25.Piece.size
#print axioms R25.Star.drop
#print axioms R25.Wins.ab
#print axioms R25.Wins.bc
#print axioms R25.Wins.cd
#print axioms R25.off
#print axioms R25.Cover.anyMiss
#print axioms R25.Star.miss
#print axioms R25.winRich
#print axioms R25.winTwo
#print axioms R25.winThree
#print axioms R25.winSmall
#print axioms R25.fourPiece
