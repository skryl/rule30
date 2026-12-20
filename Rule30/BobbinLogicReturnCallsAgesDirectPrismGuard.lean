import Rule30.BobbinLogicReturnCallsAgesDirectPrismRing
import Rule30.BobbinLogicTailOptions

/-! Check for phase-four traps after a forced clock prefix, with no
assumption about the words to be returned by the middle controller. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Guard
open Tail.Pulse (profile)
open Tail.Pulse.Lock (follows drift row)
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 30000

def next (z : State) (p : Digit) := Exact.sendFast 0 (Normal.move p z.ones)

def room : Nat → State → State → State → Bool
  | 0,x,_,y => x.ones.length==5 || (x.write==0 && y.write==0)
  | n+1,x,m,y => x.ones.length==5 || (x.write==0 && y.write==0 &&
    [0,1,2,3,4].any (fun p =>
      room n (next x p) (next m p) (next y (p+m.write))))

variable {s x y m : Tape}

theorem followsRow (z : Tape) (p : Digit) : next (profile z) p=profile (row p z) := by
  rw [next,Exact.sendFast.eq,row,Tail.Pulse.emitted z p]
  rfl

theorem space (d : Sends s x s unitWord)
    (g : Sends (act m s) y (act m s) (rep [2] 5)) (n : Nat) :
    room n (profile x) (profile m) (profile y)=true := by
  induction n generalizing s x y m with
  | zero =>
    cases s with
    | nil =>
      have z : x=unitWord := d.2
      rw [room,z];rfl
    | cons p s =>
      rw [act] at g
      rw [room,(Tail.Pulse.Lock.stable d).1,(Tail.Pulse.Lock.stable g).1]
      simp
  | succ n ih =>
    cases s with
    | nil =>
      have z : x=unitWord := d.2
      rw [room,z];rfl
    | cons p s =>
      rw [act] at g
      rw [room,(Tail.Pulse.Lock.stable d).1,(Tail.Pulse.Lock.stable g).1,Bool.or_eq_true]
      right
      rw [beq_self_eq_true,Bool.true_and,Bool.true_and,List.any_eq_true]
      refine ⟨p,(show ∀i : Digit,i∈[0,1,2,3,4] by decide) _,?_⟩
      rw [followsRow,followsRow,followsRow,←show (send p m).write=p+(profile m).write
          from Action.translate m p]
      exact ih (Tail.Pulse.Lock.stable d).2 (Tail.Pulse.Lock.stable g).2

def rule (x m y : Tape) :=
  ∀p : Digit,drift p (Tail.Pulse.Lock.count x)=0 → drift p (Tail.Pulse.Lock.count y)=0 →
    p=4 ∨ (p=1 ∧ room 4 (profile (row 1 x)) (profile (row 1 m)) (profile (row 1 y))=false)

def cycle (x m y : Tape) :=
  ∀i : Fin 15,rule (Ring.four i.val x) (Ring.four i.val m) (Ring.four i.val y)

def trap (x m y : Tape) :=
  (3:Digit)∉x ∧ (3:Digit)∉m ∧ (3:Digit)∉y ∧ unitWord.length<x.length ∧ cycle x m y

instance (x m y : Tape) : Decidable (rule x m y) := by unfold rule;infer_instance
instance (x m y : Tape) : Decidable (cycle x m y) := by unfold cycle;infer_instance
instance (x m y : Tape) : Decidable (trap x m y) := by unfold trap;infer_instance

theorem reset (a : (3:Digit)∉x) (b : (3:Digit)∉m) (c : (3:Digit)∉y) :
    rule (Ring.four 15 x) (Ring.four 15 m) (Ring.four 15 y) ↔ rule x m y := by
  simp only [rule,(Ring.clean a 15).2,(Ring.clean c 15).2,Ring.periodic,
    Ring.repeats a,Ring.repeats b,Ring.repeats c]

theorem survives (h : trap x m y) : trap (row 4 x) (row 4 m) (row 4 y) := by
  obtain ⟨a,b,c,l,k⟩ := h
  refine ⟨(follows x a).1,(follows m b).1,(follows y c).1,
    Nat.lt_of_lt_of_le l (Tail.Clock.longer x a 4),?_⟩
  intro i
  rw [←Ring.four,←Ring.four,←Ring.four]
  by_cases e : i.val.succ=15
  · rw [e,reset a b c];exact k 0
  exact k ⟨i.val+1,by omega⟩

theorem misses (h : trap x m y) (d : Sends s x s unitWord)
    (g : Sends (act m s) y (act m s) (rep [2] 5)) : False := by
  induction s generalizing x m y with
  | nil =>
    have e : x=unitWord := d.2
    rw [e] at h
    exact Nat.lt_irrefl _ h.2.2.2.1
  | cons p s ih =>
    rw [act,Ring.zero h.2.1] at g
    have a := (Tail.Pulse.Lock.stable d).2
    have b := (Tail.Pulse.Lock.stable g).2
    cases s with
    | nil =>
      have e : row p x=unitWord := a.2
      have l := Tail.Clock.longer x h.1 p
      rw [e] at l
      exact Nat.not_le.mpr h.2.2.2.1 l
    | cons q s =>
      have k := (Tail.Pulse.Lock.stable a).1
      have z := (Tail.Pulse.Lock.stable b).1
      rw [Tail.Pulse.Lock.measure p _ h.1] at k
      rw [Tail.Pulse.Lock.measure p _ h.2.2.1] at z
      have r : rule x m y := h.2.2.2.2 0
      rcases r p k z with rfl|⟨rfl,e⟩
      · exact ih (survives h) a b
      rw [space (m:=row 1 m) a b 4] at e
      contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold.Prism.Guard
