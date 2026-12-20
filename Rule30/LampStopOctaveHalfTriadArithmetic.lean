import Rule30.LampStopOctaveHalfTriad

/-!
The low three digits coexist as actual cells. They are followed
by their three-input NAND and majority. Flipping the generated
half-adder carry changes the majority truth table. A separate
one-cell diagnostic puts low XOR (middle OR high) at that same output.
-/
namespace Rule30.LampStop.Octave.Half.Triad
open HiddenTile (Strip tick)
open HiddenTile.Cascade (edit set change)
open HiddenFollow.Phase.Bridge (Arrival)
open Ruler (frame)

def majority (b c d : Bool) := (b && c) || (b && d) || (c && d)
def pins (i : Fin 8) (x : Row) (j : Int) :=
  x j=high i ∧ x (j+6)=low i ∧ x (j+7)=(!(middle i && low i)) ∧
  x (j+9)=middle i ∧ x (j+10)=(middle i ^^ low i)

def reverse (x : Row) (j : Int) := set x j (!(x j))
def last (n : Nat) := (tick (tick (tick (tick n)))).testBit 2

private theorem truth : ∀i : Fin 8,
    let z := contact i
    z.testBit 0=high i ∧ z.testBit 6=low i ∧ z.testBit 7=(!(middle i && low i)) ∧
    z.testBit 9=middle i ∧ z.testBit 10=(middle i ^^ low i) ∧
    (tick (tick (tick z))).testBit 0=(!(low i && middle i && high i)) ∧
    last z=majority (low i) (middle i) (high i) ∧
    last (change z 7 (!(z.testBit 7)))=(high i && (low i || !middle i)) ∧
    last (change z 4 (!(z.testBit 4)))=(low i ^^ (middle i || high i)) := by
  decide +kernel

variable {x y : Row} {j : Int} {i : Fin 8} {k z : Nat}

theorem cells (h : Strip x j 11 (contact i)) : pins i x j := by
  obtain ⟨a,b,c,d,e,_⟩ := truth i
  have g := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at g
  exact ⟨g.trans a,(h 6 (by decide)).trans b,(h 7 (by decide)).trans c,
    (h 9 (by decide)).trans d,(h 10 (by decide)).trans e⟩

private theorem four (h : Strip x j 11 z) : frame x 4 (j+2)=last z := by
  rw [←Ruler.origin x] at h
  exact h.next.next.next.next 2 (by decide)

private theorem alter (h : Strip x j 11 z) (n : Nat) (l : n<11) :
    frame (reverse x (j+↑n)) 4 (j+2)=last (change z n (!(z.testBit n))) := by
  unfold reverse
  rw [h n l]
  exact four (edit h n _)

theorem compute (h : Strip x j 11 (contact i)) :
    frame x 3 j=(!(low i && middle i && high i)) ∧
    frame x 4 (j+2)=majority (low i) (middle i) (high i) ∧
    frame (reverse x (j+7)) 4 (j+2)=(high i && (low i || !middle i)) ∧
    frame (reverse x (j+4)) 4 (j+2)=(low i ^^ (middle i || high i)) := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := truth i
  refine ⟨?_,(four h).trans b,(alter h 7 (by decide)).trans c,(alter h 4 (by decide)).trans d⟩
  rw [←Ruler.origin x] at h
  have e := h.next.next.next 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.trans a

theorem arithmetic (h : ∀r,r<j → x r=board j y r) (a : Arrival x j 30 .high (34*k)) :
    let t := time k+10
    let r := j-176
    pins (digit k) (frame x t) r ∧
    frame x (t+3) r=(!(parity k && Gate.second k && parity (k/4))) ∧
    frame x (t+4) (r+2)=majority (parity k) (Gate.second k) (parity (k/4)) ∧
    frame (reverse (frame x t) (r+7)) 4 (r+2)=(parity (k/4) && (parity k || !Gate.second k)) ∧
    frame (reverse (frame x t) (r+4)) 4 (r+2)=(parity k ^^ (Gate.second k || parity (k/4))) := by
  have v := (issue h a).2
  obtain ⟨b,c,d,_⟩ := split k
  have u := compute v
  rw [b,c,d,←Ruler.add x _ 3,←Ruler.add x _ 4] at u
  exact ⟨cells v,u⟩

/-- The pulse date and a prefix of at most seven cells determine the entire
delay, even though the prefix alone need not be injective. -/
def common (i j : Fin 8) := min 7 (min (width i) (width j))

theorem unique {b : Nat} (t : arrival k=arrival b)
    (e : output (digit k)%2^(common (digit k) (digit b))=
      output (digit b)%2^(common (digit k) (digit b))) : k=b := by
  have q : digit k=digit b := by
    apply (by decide +kernel : ∀i j : Fin 8,
      (previous i+lag i)%272=(previous j+lag j)%272 →
      output i%2^(common i j)=output j%2^(common i j) → i=j) _ _ _ e
    unfold arrival date at t
    omega
  have r : k%8=b%8 := congrArg Fin.val q
  unfold arrival date at t
  rw [q] at t
  omega

end Rule30.LampStop.Octave.Half.Triad
