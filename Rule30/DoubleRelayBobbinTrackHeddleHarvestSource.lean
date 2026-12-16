import Rule30.DoubleRelayBobbinTrackHeddlePaceTagSource

/-! Two independent complementary pairs and their complete next two
sweeps in the ordinary two-rule tag system. The first packet's length
also controls the phase of the second packet's live writer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Pace.Tag (program packet pair)
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (a b : Bool)

def start (a b : Bool) := CTS.initial program (pair a ++ pair b)
def state (k : Nat) := iterateSource CTS.next (start a b) k
def first := packet a ++ packet b
def second := packet a ++ packet (a==b)

theorem passes :
    CTS.horizon (start a b) 1=4 ∧ (state a b 4).tape=first a b ∧
    CTS.horizon (start a b) 2=4+(first a b).length ∧
    (state a b (4+(first a b).length)).tape=second a b ∧
    CTS.horizon (start a b) 3=4+(first a b).length+(second a b).length ∧
    (first a b).length+(second a b).length≤11 := by
  cases a <;> cases b <;> decide +kernel

/-- Actual pair and packet writers, including the phase-dependent
append produced by each generated writer. -/
def Appends (k n : Nat) (u : List Bool) :=
  (state a b k).tape.head?=some true ∧ program.rules (state a b k).phase=u ∧
  CTS.frontier (start a b) k=n

theorem authors :
    Appends a b (if a then 0 else 1) 4 (packet a) ∧
    Appends a b (if b then 2 else 3) (4+(packet a).length) (packet b) ∧
    Appends a b (if a then 4 else 5) (4+(first a b).length) (packet a) ∧
    Appends a b (4+(packet a).length+(if b then 0 else 1))
      (4+(first a b).length+(packet a).length) (packet (a==b)) := by
  unfold Appends
  cases a <;> cases b <;> decide +kernel

/-- Replace just the first generated high of the double-long case.
The remaining four pending bits and the phase survive unchanged. -/
def changed : CTS.Config program :=
  {state false false 5 with tape := false :: (state false false 5).tape.drop 1}

def altered (k : Nat) :=
  if k=0 then state false false 4 else iterateSource CTS.next changed (k-1)

theorem change :
    (state false false 5).tape=[true,false,false,true,false] ∧
    changed.tape=[false,false,false,true,false] ∧
    changed.phase=(state false false 5).phase ∧
    (altered 6).tape=[true,false] ∧ (altered 6).phase.val=0 ∧
    (state false false 10).tape=[false,true,false,true,false] ∧
    (iterateSource CTS.next changed 3).tape.head?=some true ∧
    CTS.frontier changed 3=5 ∧ CTS.horizon changed 5=13 := by decide +kernel

theorem repeated (n : Nat) :
    altered (6+2*n)=altered 6 := by
  change (if _ then _ else _)=_
  rw [if_neg (by omega),show 6+2*n-1=5+2*n by omega,CTS.later]
  have h : iterateSource CTS.next changed 5=altered 6 := rfl
  rw [h]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,CTS.later,ih]
    rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
