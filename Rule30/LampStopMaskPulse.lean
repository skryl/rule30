import Rule30.LampStopMaskGate
/-!
The detector comparison covers every tick with no reset of the
stationary receiver. A singleton address reduces to the chosen
leading X mark, independent of all the other letters.
-/
namespace Rule30.LampStop.Mask
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
open Shuttle.Switch (Live patch patchAfter shift patchAlarm)
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem scanAppend (K : Nat → Bool) (p : Bool) (a w : Word) :
    scan K p (a++w)=scan (offset K a.length) (scan K p a) w := by
  induction a generalizing K p with
  | nil => rw [List.nil_append,scan,show offset K ([]:Word).length=K by funext i;simp [offset]]
  | cons b a ih =>
    rw [List.cons_append,scan,ih,scan,
      show offset (tail K) a.length=offset K (b::a).length by
        funext i;unfold offset tail;rw [List.length_cons];congr 1;omega]

theorem judgeSize (k : Bool) : (judge k).length=5 := by cases k <;> rfl

theorem effect (P a w : Word) (K : Nat → Bool) (positive b : Bool) (t : Nat) :
    let x := (code P K positive).row (a++b::w)
    let D := date P (a++b::w).length
    pulse.fires (altered x P a.length w.length t) ↔ D≤t ∧ (t-D)%17=0 ∧
      (if positive then ¬clear K (a++(!b)::w) else clear K (a++(!b)::w)) := by
  have clock : date P (a++b::w).length=
      startAt P a.length+216+(216*(5+(6*w.length+4))+21) := by
    unfold date width startAt;rw [List.length_append,List.length_cons];omega
  dsimp only
  by_cases e : t<startAt P a.length+216
  · rw [altered,patchAlarm _ _ _ (by unfold site remaining origin;omega)
      _ (by unfold tick;omega),train]
    simp only [show ¬date P (a++b::w).length≤t by omega,false_and]
  have z := after P a w K positive b
  dsimp only at z
  have q := z.alarm (p:=scan K false (a++(!b)::w)==positive)
    (by rw [Machine.execute_append,judgeActs,Machine.execute_append,acts,endActs,scanAppend,scan])
    (t-(startAt P a.length+216))
  rw [altered,←patchAfter _ _ _ _ (by unfold tick;omega),shift,Nat.add_sub_of_le (by omega),
    signal,List.length_append,judgeSize,List.length_append,length,endSize,Nat.sub_sub,←clock,
    show 216*(5+(6*w.length+4))+21≤t-(startAt P a.length+216) ↔
      date P (a++b::w).length≤t by omega] at q
  exact q

theorem compared (P a w : Word) (K : Nat → Bool) (positive b : Bool) (t : Nat) :
    let x := (code P K positive).row (a++b::w)
    let y := (code P K positive).row (a++(!b)::w)
    pulse.fires (altered x P a.length w.length t) ↔ pulse.fires (run y t) := by
  dsimp only
  have q := effect P a w K positive b t
  dsimp only at q
  rw [q,train,List.length_append,List.length_append,List.length_cons,List.length_cons]

def singleton (n j : Nat) := decide (n=j)

theorem atOnly (a w : Word) (b : Bool) :
    clear (singleton a.length) (a++b::w) ↔ b=false := by
  have eq : (a++b::w)[a.length]?=some b := by
    rw [List.getElem?_append_right (by omega),Nat.sub_self];rfl
  constructor
  · intro h
    have g := h a.length (by simp [singleton])
    rw [eq] at g
    cases b <;> simp_all
  intro h j d
  rw [singleton,decide_eq_true_eq] at d
  rw [←d,eq,h];decide

theorem critical (P a w : Word) (positive b : Bool) (t : Nat) :
    let x := (code P (singleton a.length) positive).row (a++b::w)
    let q := run x (tick P a.length) (site w.length)
    let D := date P (a++b::w).length
    q=b ∧
    (pulse.fires (run x t) ↔ D≤t ∧ (t-D)%17=0 ∧ q=positive) ∧
    (pulse.fires (altered x P a.length w.length t) ↔ D≤t ∧ (t-D)%17=0 ∧ q≠positive) := by
  have e := (marker P a w (singleton a.length) positive b).1
  dsimp only
  have q := effect P a w (singleton a.length) positive b t
  dsimp only at q
  rw [e,train,q,atOnly,atOnly]
  cases b <;> cases positive <;> simp

end Rule30.LampStop.Mask
