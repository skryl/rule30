import Rule30.DispatchSpec
import Rule30.DispatchContact

/-!
The write slot and its left neighbor are ordinary cells. The event
writes the old right neighbor into the cleared slot. The address bit
is visible nine cells to the right of that slot.
-/
namespace Rule30.Rotor.Front.Pair.Dispatch
open Ruler

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

def Entry (s : State) (second b : Bool) (y : Row) :=
  Mark (group s) (1477+span s) (pack s second b) y (-3934)

def edited (y : Row) (b g : Bool) : Row := fun j =>
  if j = -2531 then b else if j = -2532 then g else y j

def Written (s d g : Bool) (y : Row) :=
  frame y 60 (-2531)=false ∧ frame y 60 (-2530)=false ∧
  frame y 60 (-2529)=(s || d) ∧
  frame y 61 (-2531)=(s || d) ∧ frame y 61 (-2532)=g ∧
  frame y 61 (-2522)=s

private theorem before (s d g : Bool) : BeforeOk s d g := by
  cases s <;> cases d <;> cases g
  · exact Before00.pass
  · exact Before01.pass
  · exact Before20.pass
  · exact Before21.pass
  · exact Before10.pass
  · exact Before11.pass
  · exact Before10.pass
  · exact Before11.pass

private theorem write (s d g : Bool) : WriteOk s d g := by
  cases s <;> cases d <;> cases g
  · exact Write00.pass
  · exact Write01.pass
  · exact Write20.pass
  · exact Write21.pass
  · exact Write10.pass
  · exact Write11.pass
  · exact Write10.pass
  · exact Write11.pass

theorem small (second b : Bool) : card second b < 2^1477 := by
  cases second <;> cases b <;> decide +kernel

variable {s d g b c : Bool} {y : Row} {q : State}

theorem enter (h : Face q y) (w : Fits y (-3934) 1477 (card c b)) :
    Entry q c b y := by
  constructor
  · exact w.join h.1 (small _ _)
  rw [show (-3934:Int)+↑(1477+span q:Nat)= -2457+↑(span q) by omega]
  exact h.2

private theorem bounds (s d : Bool) : 1412<earlierSpan s d ∧ 1412<laterSpan s d := by
  cases s <;> cases d <;> decide

private theorem readings (s d g : Bool) :
    let x := evolve (pack (loaded s d) true g) 60
    let z := E x
    x.testBit 1403=false ∧ x.testBit 1404=false ∧ x.testBit 1405=(s || d) ∧
    z.testBit 1403=(s || d) ∧ z.testBit 1402=g ∧ z.testBit 1412=s := by
  cases s <;> cases d <;> cases g <;> decide +kernel

theorem Entry.contact (h : Entry (loaded s d) true g y) :
    Written s d g y ∧ Columns chooseEdges 61 y (-3934) ∧
    Mark (laterGroup s) (laterSpan s d) (atWrite s d g) (frame y 61) (-3934) := by
  obtain ⟨u,cu⟩ := before s d g _ _ h
  obtain ⟨v,cv⟩ := write s d g _ _ u
  rw [← add] at v
  refine ⟨?_,?_,v⟩
  · have l := bounds s d
    obtain ⟨a,r,t,p,m,k⟩ := readings s d g
    exact ⟨(u.1 1403 (by omega)).trans a,(u.1 1404 (by omega)).trans r,
      (u.1 1405 (by omega)).trans t,(v.1 1403 (by omega)).trans p,
      (v.1 1402 (by omega)).trans m,(v.1 1412 (by omega)).trans k⟩
  intro i hi
  by_cases a : i<60
  · exact cu _ a
  have z := cv 0 (by decide)
  rw [origin,Nat.mul_zero,Nat.shiftRight_zero] at z
  rw [show i=60 by omega]
  exact z

theorem Written.same (h : Written s d g y) :
    edited (frame y 61) (s || d) g=frame y 61 := by
  obtain ⟨_,_,_,a,r,_⟩ := h
  funext j
  unfold edited
  split
  · subst j;exact a.symm
  split
  · subst j;exact r.symm
  rfl

private theorem update (s d g b c : Bool) :
    deposit (atWrite s d g) b c=changed s d b c := by
  cases s <;> cases d <;> cases g <;> cases b <;> cases c <;> decide +kernel

private theorem single (b : Bool) (i : Nat) :
    b.toNat.testBit i=if i=0 then b else false := by
  cases i with
  | zero => cases b <;> decide
  | succ i =>
    rw [if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show b.toNat<2^1 by cases b <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem bit (w i : Nat) (b c : Bool) :
    (deposit w b c).testBit i=
      if i=1403 then b else if i=1402 then c else w.testBit i := by
  simp only [deposit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,single,show mask 1402=Rule30.Plan.Packed.ones _ by rfl,
    Rule30.Plan.Packed.ones_bit]
  by_cases u : i<1402
  · simp [u,show ¬1402≤i by omega,show ¬1403≤i by omega,show ¬1404≤i by omega,
      show i≠1403 by omega,show i≠1402 by omega]
  by_cases v : i≤1403
  · rcases (show i=1402 ∨ i=1403 by omega) with rfl|rfl <;> simp
  simp [u,show 1404≤i by omega,show i-1402≠0 by omega,show i-1403≠0 by omega,
    show i≠1403 by omega,show i≠1402 by omega,show 1404+(i-1404)=i by omega]

theorem revised (h : Mark (laterGroup s) (laterSpan s d) (atWrite s d g) y (-3934))
    (b c : Bool) :
    Mark (laterGroup s) (laterSpan s d) (changed s d b c) (edited y b c) (-3934) := by
  have lo := (bounds s d).2
  constructor
  · intro i hi
    rw [← update s d g,bit,edited,h.1 i hi]
    simp only [show ((-3934:Int)+i= -2531)=(i=1403) by apply propext;omega,
      show ((-3934:Int)+i= -2532)=(i=1402) by apply propext;omega]
  obtain ⟨i,hi,w⟩ := h.2
  refine ⟨i,hi,fun j hj => ?_⟩
  rw [edited,if_neg (by omega),if_neg (by omega)]
  exact w j hj

end Rule30.Rotor.Front.Pair.Dispatch
