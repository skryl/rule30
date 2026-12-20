import Rule30.GridRevisitPhaseDelayLatchRun

/-!
A common stationary detector for the two possible answers. The same
two words are tested at all dates. The last 488 or 522 ticks are
checked with all continuations east of the pulse left open.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
open HiddenFollow.Phase
open HiddenTile (Strip)
open TagRelay.Sixteen
open Ruler (frame)
open Plan.Packed (update)
open Packet (Has evolve agree)

def flag (d : Bool) := if d then 26882 else 25137
def Mark (x : Row) (i : Int) (d : Bool) := Strip x i 17 (flag d)
def start (d : Bool) := if d then 488 else 522
def obs (q t : Nat) := (q >>> (519+t))%131072

def check (d : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0,n,q,_ => decide (536≤n ∧ obs q 0=flag d)
  | t+1,n,q,c =>
    decide (536+(t+1)≤n ∧ obs q (t+1)≠26882 ∧ obs q (t+1)≠25137) &&
      check d t (n-2+(c &&& 7)) (update 1 q) (c >>> 67)

def Track (x : Row) (t : Nat) (d : Bool) :=
  Mark (frame x t) 519 d ∧ ∀r,r<t → ∀b,¬Mark (frame x r) (↑(519+(t-r):Nat)) b

variable {x : Row} {t n q m c : Nat} {d : Bool}

private theorem match_iff (h : Has x 0 (536+t) q) :
    Mark x (↑(519+t:Nat)) d ↔ obs q t=flag d := by
  have low (k : Nat) (b : k<17) : (obs q t).testBit k=x (↑(519+t:Nat)+↑k) := by
    rw [obs,show 131072=2^17 by rfl,Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,
      Nat.testBit_shiftRight,h _ (by omega),Int.zero_add,Int.natCast_add]
  constructor
  · intro e
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases p : k<17
    · rw [low _ p,e _ p]
    have o : obs q t < 2^17 := Nat.mod_lt _ (by decide)
    have f : flag d < 2^17 := by cases d <;> decide
    have z : 2^17≤2^k := Nat.pow_le_pow_right (by decide) (show 17≤k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le o z),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le f z)]
  intro e k p
  rw [←low _ p,e]

private theorem shorter {u z y r : Nat}
    (g : Ending.check y z u n q m c=true) (a : check d t n q c=true)
    (l : r≤t) (b : t≤u) :
    Ending.check (536+(t-r)) (evolve q r) r n q m c=true ∧
    (r=t → obs (evolve q r) (t-r)=flag d) ∧
    (r<t → obs (evolve q r) (t-r)≠26882 ∧ obs (evolve q r) (t-r)≠25137) := by
  induction t generalizing u r n q m c with
  | zero =>
    have e : r=0 := by omega
    subst r
    rw [check,decide_eq_true_eq] at a
    simp [Ending.check,evolve,agree,a]
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at a
    cases r with
    | zero =>
      simp [Ending.check,evolve,agree,a]
    | succ r =>
      cases u with
      | zero => omega
      | succ u =>
        rw [Ending.check,Bool.and_eq_true] at g
        rw [Ending.check,Bool.and_eq_true,show t+1-(r+1)=t-r by omega,evolve,
          Nat.succ.injEq,Nat.succ_lt_succ_iff]
        have e := ih (r:=r) g.2 a.2 (by omega) (by omega)
        exact ⟨⟨g.1,e.1⟩,e.2⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
set_option Elab.async false

theorem checked (d : Bool) :
    check d (start d) (1194+State.high.width) (seed .high true) (chart .high true)=true := by
  cases d <;> decide +kernel

theorem verified (h : Has x 0 (1194+State.high.width) (seed .high true)) (d : Bool) :
    Track x (start d) d := by
  have g := HiddenFollow.Phase.verified .high true
  rw [accepts,Bool.and_eq_true] at g
  have k : start d≤State.high.cost true := by cases d <;> decide
  have e := shorter g.2 (checked d) (Nat.le_refl _) k
  have b := ((Ending.begin h).advance e.1).1
  have u := e.2.1 rfl
  rw [Nat.sub_self] at b u
  refine ⟨(match_iff (t:=0) b).mpr u,?_⟩
  intro r l j z
  have a := shorter g.2 (checked d) (Nat.le_of_lt l) k
  have y := (match_iff ((Ending.begin h).advance a.1).1).mp z
  cases j
  · exact (a.2.2 l).2 y
  exact (a.2.2 l).1 y

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
