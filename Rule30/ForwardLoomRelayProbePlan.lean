import Rule30.ForwardLoomRelayProbeBound

/-! Use the same physical script length for every tape of the same
size. The moving Queue determines the arrival age. Silent padding
makes the script independent of that age at contact. -/
namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program)

def bound (n : Nat) := 3*n+4
def budget (n : Nat) := Couple.maximum Relay.target n (bound n)

def pick (w : Word) : ProbePlan program where
  age := Focus.duration program w 0
  address := Focus.address w
  init := start (RelayAll.phase 0 w)
  commands := commands 0 w
  extra := budget w.length-(Focus.Path.seed program).P*Focus.duration program w 0

def code := ProbePlan.code pick
def clock (w : Word) := (pick w).clock (launch 0 w)
def opening (w : Word) := run (code.row w) (pick w).ticks
def changed (w : Word) := Copy.flip (opening w) (pick w).tap

def speed (j : Nat) : Phase := Queue.phase program j

theorem batch (j : Nat) (w : Word) :
    Focus.batch program j w=unpack (writes (speed j) w) := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih =>
    have h : speed (j+3)=speed j+1 :=
      Fin.ext (rotation program j).symm
    rw [Focus.batch,ih,writes,h]
    cases b
    · rfl
    rw [if_pos rfl]
    exact congrArg (fun u => u++unpack (writes (speed j+1) w))
      (output (speed j))

theorem arrives (w : Word) :
    launch 0 w+(pick w).age=launch (pick w).address (unpack (writes 0 w)) := by
  have h := Focus.stamp program w []
  rw [List.append_nil,List.nil_append,List.length_nil,batch] at h
  exact h

theorem limit (p : Phase) (w : Word) : (unpack (writes p w)).length≤2*w.length := by
  induction w generalizing p with
  | nil => exact Nat.le_refl 0
  | cons b w ih =>
    have h := ih (p+1)
    rw [List.length_cons,writes]
    cases b
    · rw [if_neg (by decide)];omega
    rw [if_pos rfl]
    change (token _++unpack _).length≤_
    rw [List.length_append]
    have v : (token (decide (p=2))).length≤2 := by cases decide (p=2) <;> decide
    omega

theorem padded (w : Word) : (pick w).ticks+(pick w).extra=budget w.length := by
  have h : (pick w).age≤2^(9*w.length) := by
    apply Nat.le_trans (Nat.le_add_left _ (launch 0 w))
    rw [arrives]
    apply Nat.le_trans (Queue.range ..).2
    apply Nat.pow_le_pow_right (by decide)
    change 3*w.length+3*(unpack (writes 0 w)).length≤_
    have := limit 0 w
    omega
  apply Nat.add_sub_of_le
  apply Nat.mul_le_mul_left (Focus.Path.seed program).P
  apply Nat.le_trans h
  apply Nat.pow_le_pow_right (by decide)
  change 9*w.length≤3*bound w.length+3*(w.length+2*bound w.length)
  rw [bound]
  omega

theorem shared (u v : Word) (l : u.length=v.length) (h : commands 0 u=commands 0 v) :
    (pick u).ops=(pick v).ops := by
  have e : (pick u).normalize=(pick v).normalize := by
    funext s
    simp only [ProbePlan.normalize,ProbePlan.sense,pick,RelayAll.phase,Focus.address,l]
  rw [ProbePlan.ops,ProbePlan.ops,ProbePlan.script,ProbePlan.script,
    ProbePlan.hold,ProbePlan.hold,padded,padded,l,e]
  change Switch.build (_::(_++commands 0 u))=Switch.build (_::(_++commands 0 v))
  rw [h]

theorem delay (w : Word) :
    (pick w).signal=(pick w).ticks+31+21736*(1+budget w.length+(2*w.length+2)) := by
  rw [ProbePlan.signal,padded]
  exact congrArg (fun n => (pick w).ticks+31+21736*(1+budget w.length+n)) (length 0 w)

end Rule30.ForwardLoom.RelayAll.Probe
