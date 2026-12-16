import Rule30.TideRegisterPort
import Rule30.TideWatchOutcomes

/-! A recurring data port. Toggle a high to send zero or leave it
high to send one. Reading the local response takes one tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
variable {p : Plan}

def Safe (p : Plan) := ∀n i,p n=some i → 374<n ∧
  (36≤i ∨ (n%22=18 ∧ i=27))

theorem Safe.outside (h : Safe p) : outside p := by
  intro n i g
  have := h n i g
  omega

def value (p : Plan) (t : Nat) := word (seed true) p t

def tape (p : Plan) (t : Nat) := path (row true) p t

theorem packedAt (h : Safe p) (t : Nat) : TapeLane (tape p t) (value p t) :=
  packed _ _ h.outside t

theorem sameStart (h : Safe p) (l : n≤374) :
    value p n=word (seed true) (plan false false false) n := by
  unfold value
  induction n with
  | zero => rfl
  | succ n ih =>
    have z : p (n+1)=none := by
      cases e : p (n+1) with
      | none => rfl
      | some i => have := h _ _ e;omega
    rw [word,word,ih (by omega),z,inactive]

theorem ready (h : Safe p) (l : 374≤t) : wide t (value p t)=true := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases k : t+1=374
    · rw [k,sameStart h (by decide)]
      exact admitWide steady.2
    have a := nextWide (ih (by omega))
    change wide (t+1) (mask (Rule30.TideKernel.Watch.tick t (value p t)) (p (t+1)))=true
    cases e : p (t+1) with
    | none => exact a
    | some i =>
      rcases (h _ _ e).2 with f|⟨g,rfl⟩
      · exact (sameWide (erase _ f) _).trans a
      exact writeWide a g

theorem still (h : Safe p) (t : Nat) : sensor (row true) p t=tone t := by
  rw [output _ _ h.outside]
  by_cases l : t<374
  · rw [←show value p t=word (seed true) p t from rfl,sameStart h (Nat.le_of_lt l)]
    exact steady.1 ⟨t,l⟩
  exact readWide (ready h (by omega))

theorem inactivePort (h : Safe p) : ¬heard (sensor (row true) p) :=
  silence (still h)

theorem fromTape (g : TapeLane x n) (d : Nat) : wrd x 33 d=n/2^27%2^d := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<d
  · rw [Center.word_bit _ _ e,Nat.testBit_mod_two_pow,decide_eq_true e,Bool.true_and,
      ←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,
      show 33+↑i=(6:Int)+↑(27+i:Nat) by omega,g]
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt e)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) m),
    Nat.testBit_mod_two_pow,decide_eq_false e,Bool.false_and]

def inspect (x : Row) := (0x5011511110111111:Nat).testBit (wrd x 33 6)

def slot (n : Nat) := 392+22*n

theorem response (h : Safe p) (l : 374<t) (e : t%22=18) :
    inspect (tape p (t+1))=tape p t 33 := by
  rw [inspect,fromTape (packedAt h _) 6]
  change decode (value p (t+1))=tape p t 33
  rw [show tape p t 33=(value p t).testBit 27 from packedAt h _ 27,
    ←retrieve (ready h (Nat.le_of_lt l)) e]
  apply readback
  change mask (Rule30.TideKernel.Watch.tick t (value p t)) (p (t+1))%2^36=_
  cases z : p (t+1) with
  | none => rfl
  | some i =>
    have := h _ _ z
    exact erase _ (by omega)

theorem written (h : Safe p) (l : 374<t) (e : t%22=18) :
    tape p t 33=decide (p t≠some 27) := by
  cases t with
  | zero => omega
  | succ t =>
    have g := quietHigh (ready h (t:=t) (by omega)) (by omega)
    rw [show tape p (t+1) 33=(value p (t+1)).testBit 27 from packedAt h _ 27]
    change (mask (Rule30.TideKernel.Watch.tick t (value p t)) (p (t+1))).testBit 27=_
    cases p (t+1) with
    | none => exact g
    | some i =>
      rw [mask,Nat.testBit_xor,Nat.testBit_two_pow,g]
      by_cases q : i=27 <;> simp [q]

def feed (data : Nat → Bool) : Plan := fun t =>
  if 374<t ∧ t%22=18 ∧ data ((t-392)/22)=false then some 27 else none

theorem feedSafe (data : Nat → Bool) : Safe (feed data) := by
  intro n i g
  unfold feed at g
  split at g
  · cases g;omega
  contradiction

theorem stream (data : Nat → Bool) (n : Nat) :
    tape (feed data) (slot n) 33=data n ∧
    inspect (tape (feed data) (slot n+1))=data n ∧
    ¬heard (sensor (row true) (feed data)) := by
  have h := feedSafe data
  have l : 374<slot n := by unfold slot;omega
  have e : slot n%22=18 := by unfold slot;omega
  rw [response h l e,written h l e]
  have j : (slot n-392)/22=n := by unfold slot;omega
  refine ⟨?_,?_,inactivePort h⟩ <;> cases f : data n <;> simp [feed,l,e,j,f]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register
