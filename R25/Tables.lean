module

public import R25.Sections

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
abbrev E := K × K
abbrev D := K × K × K × K
abbrev Edge := Fin 10
abbrev Shape := Fin 16

/- Use the four unit vectors and their sum as the five letters.
The ten edges in lexicographic order index shapes 0 through 9 (planes).
Shapes 10 through 14 delete one letter, and shape 15 is the full circuit.
The projection for an edge sends its endpoints to the two unit vectors
of E and all other letters to their sum. -/
def q (i : Fin 5) : D :=
  match i.val with
  | 0 => (1,0,0,0)
  | 1 => (0,1,0,0)
  | 2 => (0,0,1,0)
  | 3 => (0,0,0,1)
  | _ => (1,1,1,1)

def shape (s : Shape) : Finset D :=
  match s.val with
  | 0 => {(0,0,0,0),(1,1,1,0),(1,1,0,1),(0,0,1,1)}
  | 1 => {(0,0,0,0),(1,1,1,0),(0,1,0,1),(1,0,1,1)}
  | 2 => {(0,0,0,0),(0,1,1,0),(1,1,0,1),(1,0,1,1)}
  | 3 => {(0,0,0,0),(0,1,1,0),(0,1,0,1),(0,0,1,1)}
  | 4 => {(0,0,0,0),(1,1,1,0),(1,0,0,1),(0,1,1,1)}
  | 5 => {(0,0,0,0),(1,0,1,0),(1,1,0,1),(0,1,1,1)}
  | 6 => {(0,0,0,0),(1,0,1,0),(1,0,0,1),(0,0,1,1)}
  | 7 => {(0,0,0,0),(1,1,0,0),(1,0,1,1),(0,1,1,1)}
  | 8 => {(0,0,0,0),(1,1,0,0),(1,0,0,1),(0,1,0,1)}
  | 9 => {(0,0,0,0),(1,1,0,0),(1,0,1,0),(0,1,1,0)}
  | 10 => {(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)}
  | 11 => {(1,0,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)}
  | 12 => {(1,0,0,0),(0,1,0,0),(0,0,0,1),(1,1,1,1)}
  | 13 => {(1,0,0,0),(0,1,0,0),(0,0,1,0),(1,1,1,1)}
  | 14 => {(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)}
  | _ => {(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1)}

def letters := shape 15

def pr (f : Edge) (x : D) : E :=
  match f.val with
  | 0 => (x.1 + x.2.2.1 + x.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2)
  | 1 => (x.1 + x.2.1 + x.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2)
  | 2 => (x.1 + x.2.1 + x.2.2.1, x.2.1 + x.2.2.1 + x.2.2.2)
  | 3 => (x.1 + x.2.1 + x.2.2.1 + x.2.2.2, x.2.1 + x.2.2.1 + x.2.2.2)
  | 4 => (x.1 + x.2.1 + x.2.2.2, x.1 + x.2.2.1 + x.2.2.2)
  | 5 => (x.1 + x.2.1 + x.2.2.1, x.1 + x.2.2.1 + x.2.2.2)
  | 6 => (x.1 + x.2.1 + x.2.2.1 + x.2.2.2, x.1 + x.2.2.1 + x.2.2.2)
  | 7 => (x.1 + x.2.1 + x.2.2.1, x.1 + x.2.1 + x.2.2.2)
  | 8 => (x.1 + x.2.1 + x.2.2.1 + x.2.2.2, x.1 + x.2.1 + x.2.2.2)
  | _ => (x.1 + x.2.1 + x.2.2.1 + x.2.2.2, x.1 + x.2.1 + x.2.2.1)

/-- Bit j records an omitted value of the projection of shape s.
Only the implications in mask_ok are needed from this table. -/
def mask (f : Edge) (s : Shape) : Nat :=
  match f.val with
  | 0 => (match s.val with
      | 0 => 14
      | 1 => 12
      | 2 => 12
      | 3 => 12
      | 4 => 10
      | 5 => 10
      | 6 => 10
      | 7 => 0
      | 8 => 0
      | 9 => 0
      | 10 => 3
      | 11 => 5
      | 12 => 1
      | 13 => 1
      | 14 => 1
      | _ => 1)
  | 1 => (match s.val with
      | 0 => 12
      | 1 => 14
      | 2 => 12
      | 3 => 12
      | 4 => 10
      | 5 => 0
      | 6 => 0
      | 7 => 10
      | 8 => 10
      | 9 => 0
      | 10 => 3
      | 11 => 1
      | 12 => 5
      | 13 => 1
      | 14 => 1
      | _ => 1)
  | 2 => (match s.val with
      | 0 => 12
      | 1 => 12
      | 2 => 14
      | 3 => 12
      | 4 => 0
      | 5 => 10
      | 6 => 0
      | 7 => 10
      | 8 => 0
      | 9 => 10
      | 10 => 3
      | 11 => 1
      | 12 => 1
      | 13 => 5
      | 14 => 1
      | _ => 1)
  | 3 => (match s.val with
      | 0 => 12
      | 1 => 12
      | 2 => 12
      | 3 => 14
      | 4 => 0
      | 5 => 0
      | 6 => 10
      | 7 => 0
      | 8 => 10
      | 9 => 10
      | 10 => 3
      | 11 => 1
      | 12 => 1
      | 13 => 1
      | 14 => 5
      | _ => 1)
  | 4 => (match s.val with
      | 0 => 12
      | 1 => 10
      | 2 => 0
      | 3 => 0
      | 4 => 14
      | 5 => 12
      | 6 => 12
      | 7 => 10
      | 8 => 10
      | 9 => 0
      | 10 => 1
      | 11 => 3
      | 12 => 5
      | 13 => 1
      | 14 => 1
      | _ => 1)
  | 5 => (match s.val with
      | 0 => 12
      | 1 => 0
      | 2 => 10
      | 3 => 0
      | 4 => 12
      | 5 => 14
      | 6 => 12
      | 7 => 10
      | 8 => 0
      | 9 => 10
      | 10 => 1
      | 11 => 3
      | 12 => 1
      | 13 => 5
      | 14 => 1
      | _ => 1)
  | 6 => (match s.val with
      | 0 => 12
      | 1 => 0
      | 2 => 0
      | 3 => 10
      | 4 => 12
      | 5 => 12
      | 6 => 14
      | 7 => 0
      | 8 => 10
      | 9 => 10
      | 10 => 1
      | 11 => 3
      | 12 => 1
      | 13 => 1
      | 14 => 5
      | _ => 1)
  | 7 => (match s.val with
      | 0 => 0
      | 1 => 12
      | 2 => 10
      | 3 => 0
      | 4 => 12
      | 5 => 10
      | 6 => 0
      | 7 => 14
      | 8 => 12
      | 9 => 10
      | 10 => 1
      | 11 => 1
      | 12 => 3
      | 13 => 5
      | 14 => 1
      | _ => 1)
  | 8 => (match s.val with
      | 0 => 0
      | 1 => 12
      | 2 => 0
      | 3 => 10
      | 4 => 12
      | 5 => 0
      | 6 => 10
      | 7 => 12
      | 8 => 14
      | 9 => 10
      | 10 => 1
      | 11 => 1
      | 12 => 3
      | 13 => 1
      | 14 => 5
      | _ => 1)
  | _ => (match s.val with
      | 0 => 0
      | 1 => 0
      | 2 => 12
      | 3 => 10
      | 4 => 0
      | 5 => 12
      | 6 => 10
      | 7 => 12
      | 8 => 10
      | 9 => 14
      | 10 => 1
      | 11 => 1
      | 12 => 1
      | 13 => 3
      | 14 => 5
      | _ => 1)

def code (y : E) := y.1.val + 2 * y.2.val
def missing (f : Edge) (s : Shape) (y : E) : Bool := (mask f s).testBit (code y)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem letter_list (x : D) : x ∈ letters ↔ ∃ i, x = q i := by
  revert x; decide +kernel

theorem prLetter : ∀ f : Edge, (∀ x ∈ letters, pr f x ≠ 0) ∧ Function.Surjective (pr f) := by
  unfold Function.Surjective
  decide +kernel

theorem hasSize : ∀ s, (shape s).card ≤ 5 := by decide +kernel

theorem mask_ok : ∀ f s, (∀ x ∈ shape s, missing f s (pr f x) = false) ∧
    (mask f s ≠ 0 → ∃ y, missing f s y = true) := by decide +kernel

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 5000
/-- After translating one point to zero, a and b are intersecting pairs.
If their sum is present, every point lies in the triangle plane.
All remaining compatible points belong to one translated circuit. -/
theorem extendPair : ∀ a b : D, a ≠ 0 → b ≠ 0 → a ≠ b →
    a ∉ letters → b ∉ letters → a+b ∉ letters →
    ∃ p : Shape, p.val < 10 ∧ 0 ∈ shape p ∧ a ∈ shape p ∧ b ∈ shape p ∧
    (∀ x : D, x ∉ letters → x+a ∉ letters → x+b ∉ letters → x+(a+b) ∉ letters →
      x ∈ shape p) ∧
    ∃ i : Fin 5, ∀ x : D, x ∉ letters → x+a ∉ letters → x+b ∉ letters →
      x ≠ a+b → x+q i ∈ letters := by decide +kernel


theorem oneMore : ∀ a : D, a ∉ letters →
    ∃ p : Shape, p.val < 10 ∧ 0 ∈ shape p ∧ a ∈ shape p ∧
    ∃ i : Fin 5, q i ∈ letters ∧ a+q i ∈ letters := by decide +kernel

theorem eraseLetter : ∀ y ∈ letters, ∃ s : Shape, 10 ≤ s.val ∧ s.val < 15 ∧
    ∀ x ∈ letters, x ≠ y → x ∈ shape s := by decide +kernel

theorem lettersCard : letters.card = 5 := by decide +kernel
theorem notZeroLetter : (0 : D) ∉ letters := by decide +kernel
theorem starMiss : ∀ f s, 10 ≤ s.val → mask f s ≠ 0 := by decide +kernel
theorem maskBound : ∀ f s, mask f s < 16 := by decide +kernel

-- A three-element set plus a line, or lines of different directions.
def rich (m n : Nat) : Bool :=
  (m == 14 && (n == 14 || n == 10 || n == 12 || n == 3 || n == 5)) ||
  (n == 14 && (m == 10 || m == 12)) ||
  (m == 10 && (n == 12 || n == 3)) || (m == 12 && (n == 10 || n == 5))

theorem richOK : ∀ m n : Fin 16, rich m n = true →
    ∀ y : E, ∃ x : E, m.val.testBit (code x) = true ∧ n.val.testBit (code (y+x)) = true := by
  decide +kernel

theorem pairChoice : ∀ p s : Shape, p.val < 10 → s.val < 15 →
    ∃ f, rich (mask f p) (mask f s) = true := by decide +kernel

theorem tripleChoice : ∀ p s t : Shape, p.val < 10 → s.val < 10 → t.val < 10 →
    ∃ f, (rich (mask f p) (mask f s) = true ∧ mask f t ≠ 0) ∨
      (rich (mask f p) (mask f t) = true ∧ mask f s ≠ 0) ∨
      (rich (mask f s) (mask f t) = true ∧ mask f p ≠ 0) := by decide +kernel

theorem prAdd : ∀ f x y, pr f (x+y) = pr f x + pr f y := by decide +kernel

def linearOfAdd {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V → W) (h : ∀ x y, f (x+y) = f x + f y) : V →ₗ[K] W where
  toFun := f
  map_add' := h
  map_smul' := by
    intro c x
    have hz : f 0 = 0 := by simpa using h 0 0
    rcases bit c with e|e <;> simp [e,hz]

def πD (f : Edge) := linearOfAdd (pr f) (prAdd f)

end R25

#print axioms R25.letter_list
#print axioms R25.prLetter
#print axioms R25.hasSize
#print axioms R25.mask_ok
#print axioms R25.extendPair
#print axioms R25.oneMore
#print axioms R25.eraseLetter
#print axioms R25.lettersCard
#print axioms R25.notZeroLetter
#print axioms R25.starMiss
#print axioms R25.maskBound
#print axioms R25.richOK
#print axioms R25.pairChoice
#print axioms R25.tripleChoice
#print axioms R25.prAdd
