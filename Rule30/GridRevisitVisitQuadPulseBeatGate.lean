import Rule30.GridRevisitVisitQuadPulseBeatRun

/-!
The 73-cell plate contains the 14-cell detector at its lower end. Its generated zero flag and the low register bit are two distinct ordinary cells at tick 13.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Divider
open Twin.Stage
open Field.Link

def raw : Nat := 0x777f25a0852fd05b30
def head (v : Bool) := (digits (if v then "2121220122020" else "2121220122021")).reverse
def tail (v : Bool) := digits (if v then "21200212" else "2212002")
def gate (b c : Bool) : Nat := 0x3f242feb136f868+b.toNat+4*c.toNat
def rest := (digits "0121220002021212120021220202002020").reverse

def Prep (x : Tape) (n : Nat) := Window x n 73 raw.testBit
def State (x : Tape) (n : Nat) (v b c : Bool) :=
  Future x (n+12) (tail v) ∧ Window x (n+12) 61 (gate b c).testBit

variable {x : Tape} {n i : Nat} {v b c : Bool}

theorem split (q : Prep x n) : Header .rise x n := by
  have e : ∀j : Fin 14, raw.testBit j.val=(word .rise).testBit j.val := by decide +kernel
  intro j l
  exact (q j (Nat.lt_of_lt_of_le l (by decide))).trans (e ⟨j,l⟩)

theorem inspect (v : Bool) : examine 10 raw [] (prior v) ((head v).reverse++tail v)=true := by
  cases v <;> decide +kernel

private theorem code (v : Bool) :
    Repeat.manyBits (head v) (raw >>> 12) % 2^61 = gate v false := by
  cases v <;> decide +kernel

theorem enter (hn : 2≤n) (h : Running x n i false) (q : Prep x n) :
    State (steps x 13) n (i==0) (i==0) false := by
  have f : Future x n (prior (i==0)) := by
    cases i with
    | zero => exact h.mark.future
    | succ i =>
      rw [Nat.add_comm] at h
      exact h.pulses.split.1.future
  have w : Window x n (10+2) raw.testBit := fun j l => q j (by omega)
  have m : Window x (n+12) 61 (raw >>> 12).testBit := by
    intro j l
    rw [Nat.add_assoc,q _ (by omega),Nat.testBit_shiftRight]
  have u := inspect (i==0)
  rw [past_irrelevant (by unfold prior;split <;> decide : 4≤(prior (i==0)).length)
    _ _ _ (trace x n 4)] at u
  obtain ⟨r,t⟩ := Live.split (examine_ok (l:=10) hn w rfl f u)
  have l : (head (i==0)).length=13 := by cases (i==0) <;> rfl
  rw [At,l] at r
  rw [l] at t
  refine ⟨t,?_⟩
  intro j p
  change drop (steps x 13) (n+12) j=_
  have y := fillLocalMany (x:=drop x (n+12)) (y:=(raw >>> 12).testBit) m (head (i==0)) j p
  rw [Repeat.before,r,y,Repeat.many_ok,←code,Nat.testBit_mod_two_pow,
    decide_eq_true p,Bool.true_and]

theorem State.raw (p : State x n v b c) : x (n+12)=b ∧ x (n+14)=c := by
  have g := p.2 0 (by decide)
  have q := p.2 2 (by decide)
  exact ⟨g.trans (by cases b <;> cases c <;> rfl),q.trans (by cases b <;> cases c <;> rfl)⟩

theorem State.flag (p : State x n v b c) (z : Bool) :
    State (RingScan.replace x (n+12) z) n v z c := by
  have e : ∀b c z : Bool, ∀j : Fin 61,
      (if j.val=0 then z else (gate b c).testBit j.val)=(gate z c).testBit j.val := by
    decide +kernel
  refine ⟨Race.Guard.agree (by omega) p.1 (fun _ l => (if_neg (Nat.ne_of_lt l)).symm),?_⟩
  intro j l
  simp only [RingScan.replace,show (n+12+j=n+12)=(j=0) by simp,p.2 j l]
  exact e b c z ⟨j,l⟩

theorem State.low (p : State x n v b c) (z : Bool) :
    State (RingScan.replace x (n+14) z) n v b z := by
  have e : ∀b c z : Bool, ∀j : Fin 61,
      (if j.val=2 then z else (gate b c).testBit j.val)=(gate b z).testBit j.val := by
    decide +kernel
  refine ⟨Race.Guard.agree (by omega) p.1 (fun _ l => (if_neg (by omega)).symm),?_⟩
  intro j l
  simp only [RingScan.replace,show (n+12+j=n+14)=(j=2) by apply propext;omega,p.2 j l]
  exact e b c z ⟨j,l⟩

end Quad.Pulse.Beat.Divider

end Rule30.Grid.Revisit.Visit
