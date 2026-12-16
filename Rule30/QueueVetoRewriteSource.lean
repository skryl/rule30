import Rule30.QueueVetoRewriteBlocks

/-! The two source behaviors. The active case drains after the
generated guard. The other enters a cycle with unbounded period
parameter, checked for absence of the guard on every command. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (b : Bool) (n : Nat)

def count := 2*(n+2)+2
def slot := if b then token else []
def input := b::(copies twins (n+2)++[false])
def payload := copies pair (n+2)
def output := slot b++payload n
def current := state program (input b n)
def recurring := second (copies loop (n+3))

theorem size (m : Nat) (w : Word) : (copies w m).length=w.length*m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem length : (input b n).length=count n := by
  simp [input,count,size,twins]

private theorem begin (w : Word) :
    Walk (first (b::true::w)) 1 (second (true::(w++slot b))) := by
  constructor
  · cases b <;> simp [iterateSource,first,second,CTS.next,CTS.initial,program,slot]
  intro i l
  have : i=0 := by omega
  rw [this]
  cases b <;> rfl

theorem written :
    Walk (first (input b n)) (count n) (first (output b n)) := by
  have a : Walk (first (input b n)) 1
      (second (copies twins (n+2)++(false::slot b))) := by
    simpa [input,copies,twins,List.append_assoc] using
      begin b (true::(copies twins (n+1)++[false]))
  have z := a.thenDo (letters.all (n+2) (false::slot b))
  rw [List.cons_append] at z
  rw [count,show 2*(n+2)+2=1+2*(n+2)+1 by omega]
  exact z.thenDo (last _)

theorem generated : current b n (count n)=first (output b n) := (written b n).1

theorem head : (current b n (count n)).tape.head?=some b := by
  rw [generated]
  cases b <;> rfl

theorem retained (i : Nat) (l : i<count n) : ¬marked (current b n i) :=
  fun h => Bool.false_ne_true (((written b n).2 i l).symm.trans h)

theorem reached : marked (current false n (count n)) := by
  rw [generated]
  rfl

theorem drained : CTS.halted (current false n (count n+6*(n+2)+6*(n+2))) := by
  have a := brokenAll (n+2) []
  rw [List.append_nil,List.nil_append] at a
  rw [current,state,plus,plus]
  change CTS.halted (iterateSource CTS.next
    (iterateSource CTS.next (current false n (count n)) _) _)
  rw [generated,show output false n=copies pair (n+2) from rfl,a,emptyAll]
  rfl

def entrySteps := count n+3+6*(n+2)+6*(n+3)
def period := 12*(n+3)

theorem enters :
    Walk (first (input true n)) (entrySteps n) (recurring n) := by
  have a := (written true n).thenDo (lead (copies pair (n+2)))
  have d := a.thenDo (send.all (n+2) echo)
  exact d.thenDo (double.cycle (n+3))

theorem cycles (j : Nat) : Walk (first (input true n)) (entrySteps n+period n*j) (recurring n) := by
  induction j with
  | zero => exact enters n
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.thenDo (cycle.cycle (n+3))

theorem safe (i : Nat) : ¬marked (current true n i) := by
  have a := (cycles n i).2 i
  have h : 1*i≤period n*i := Nat.mul_le_mul_right _ (by unfold period;omega)
  rw [Nat.one_mul] at h
  exact fun v => Bool.false_ne_true ((a (by unfold entrySteps;omega)).symm.trans v)

private theorem permanent {s : CTS.Config program} {i j : Nat} (l : i≤j)
    (h : CTS.halted (iterateSource CTS.next s i)) :
    CTS.halted (iterateSource CTS.next s j) := by
  rw [show j=i+(j-i) by omega,plus]
  generalize e : iterateSource CTS.next s i=v at *
  have u : CTS.next v=v := by
    cases v with
    | mk p w =>
      change w=[] at h
      rw [h]
      rfl
  induction (j-i) with
  | zero => exact h
  | succ t ih => rw [iterateSource,u];exact ih

theorem alive : live program (input b n) (count n+1) := by
  intro i l h
  have z : CTS.halted (current b n (count n)) := permanent (Nat.le_of_lt_succ l) h
  have a := head b n
  rw [show (current b n (count n)).tape=[] from z] at a
  contradiction

theorem productive (i : Nat) : ¬CTS.halted (current true n i) := by
  intro h
  have u := Nat.mul_le_mul_right i (show 1≤period n by unfold period;omega)
  rw [Nat.one_mul] at u
  have a : CTS.halted (current true n (entrySteps n+period n*i)) :=
    permanent (by omega) h
  change CTS.halted (iterateSource CTS.next (first (input true n)) _) at a
  rw [(cycles n i).1] at a
  exact List.cons_ne_nil _ _ a

theorem halting : Halts CTS.next CTS.halted (first (input b n)) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,drained n⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => productive n i h) (by decide)

theorem agrees : Halts CTS.next marked (first (input b n)) ↔
    Halts CTS.next CTS.halted (first (input b n)) := by
  rw [halting]
  cases b
  · exact iff_of_true ⟨_,reached n⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => safe n i h) (by decide)

end Rule30.QueueVeto.Rewrite
