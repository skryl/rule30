import Rule30.LampStopBorrowToggleContactOctetFieldWire
import Rule30.HiddenSparkMemory
import Rule30.TransitLagWrite

/-!
Taps on the same orbit as the three-register controller.
For digit i, compare the board at entry with the board after 2^i
visits. The rightmost differing ray is a physical wire that always
complements when advanced by that time, even between visits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
open HiddenSpark (Digit)
open Ruler.Tapped.Flow (Digital)
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7900

def span (i : Nat) := 12288*2^i

theorem apart (d : Bool) (i : Nat) : frame (start d) (span i) ≠ start d := by
  have p : 0<span i := Nat.mul_pos (by decide) (Nat.two_pow_pos i)
  intro e
  rw [start,←Ruler.add] at e
  have a := (edge d (157+span i)).1
  rw [e,(edge d 157).2 _ (by omega)] at a
  contradiction

theorem existsDigit (d : Bool) (i : Nat) :
    ∃j,j≤8 ∧ Digit (start d) (span i) j := by
  obtain ⟨j,h⟩ := exists_rightmost (r:=8) (apart d i)
    (fun k l=>ground d (2^i) k (by omega))
  refine ⟨j,?_,⟨h⟩⟩
  exact Int.le_of_not_gt (fun l=>h.1 (ground d (2^i) _ (by omega)))

noncomputable def tap (d : Bool) (i : Nat) := Classical.choose (existsDigit d i)
theorem western (d : Bool) (i : Nat) : tap d i≤8 := (Classical.choose_spec (existsDigit d i)).1
theorem digit (d : Bool) (i : Nat) : Digit (start d) (span i) (tap d i) :=
  (Classical.choose_spec (existsDigit d i)).2

theorem twice (i : Nat) : span (i+1)=span i+span i := by
  rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem grows (d : Bool) (i : Nat) : tap d (i+1)<tap d i := by
  apply Int.lt_of_not_ge
  intro l
  have g := (digit d i).double 0 _ l
  rw [Nat.zero_add,Ruler.origin,←twice] at g
  exact (digit d (i+1)).edge.1 g

noncomputable def bank (d : Bool) (k i : Nat) := visitAt d k (tap d i)

theorem digital (d : Bool) : Digital (bank d) := by
  intro i n
  rw [bank,bank,visitAt,visitAt,Nat.mul_add]
  exact (digit d i).flip _

theorem every (d : Bool) (m : Nat) (w : Arithmetic.Tape) :
    ∃k,k<2^m ∧ ∀r,Arithmetic.Agree m (bank d (k+2^m*r)) w :=
  Transit.Lag.assign (digital d) m w

theorem operation (d : Bool) {a b n : Nat} (l : a<b) (u : b<n) :
    Transit.Lag.Gate (bank d) a b n :=
  Transit.Lag.operation (digital d) l u

def ray (i : Fin 5) : Nat := match i.val with
  | 0 => 7
  | 1 => 5
  | 2 => 4
  | 3 => 2
  | _ => 0

private theorem physical : ∀d,∀i : Fin 5,
    let r := ray i
    let a := (atVisit d (2^i.val)).bits true true
    let b := (initial d).bits true true
    r<9 ∧ a.testBit r≠b.testBit r ∧
      ∀k : Fin 9,r<k.val → a.testBit k.val=b.testBit k.val := by
  decide +kernel

/-- Three instruction bits and the higher bit of each accumulator
are the first five active digits, without any decoding. -/
theorem low (d : Bool) (i : Fin 5) : tap d i.val=↑(ray i) := by
  obtain ⟨l,u,r⟩ := physical d i
  apply (digit d i.val).edge.unique
  change Rightmost (visitAt d (2^i.val)) (start d) ↑(ray i)
  have v := controller d (2^i.val)
  have w := beginning d
  constructor
  · rw [←Int.zero_add (↑(ray i)),←v _ l,←w _ l]
    exact u
  intro j e
  by_cases t : 9≤j
  · exact ground d _ j t
  have a : j.toNat<9 := by omega
  have h := r ⟨j.toNat,a⟩ (by simp only;omega)
  dsimp only at h
  rw [v _ a,w _ a,show 0+↑j.toNat=j by omega] at h
  exact h

theorem onward (d : Bool) (i : Nat) : tap d (4+i)≤-↑i := by
  induction i with
  | zero =>
    have h := low d 4
    change tap d 4=0 at h
    rw [Nat.add_zero]
    omega
  | succ i ih =>
    have := grows d (4+i)
    rw [←Nat.add_assoc]
    omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
