import Rule30.LampStopOctaveBinaryAlarm
import Rule30.LampStopOctaveResume

/-!
A causal test at the junction between the two input words.
When X is zero or one, flipping just one generated cell switches
the subsequent branch exactly as swapping these starting X values
would. Every later command and the initial Y input stay fixed.
-/
namespace Rule30.LampStop.Octave.Three
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Grid.Revisit.PhaseCounter
open TrackSpool.Quotient
open HiddenTile.Register (detector)

variable {Q : Type} (p : Program Q) (q : Q) (u v : List Bool)

def whenTap := ready u+63
def whereTap := port u v-4
def changed := Tap.changed (run (board p q u v) (ready u)) (port u v)
def altered (t : Nat) :=
  if t<whenTap u then run (board p q u v) t
  else run (changed p q u v) (t-whenTap u)

theorem raw :
    run (board p q u v) (whenTap u) (whereTap u v)=decide (value u=0) := by
  obtain ⟨h,w⟩ := junction p q u v
  have a : seam++tail p q v=.s34::(.s34::tail p q v) := rfl
  have l : (seam++tail p q v).length=120*(v.length+2)+2 := remaining p q v
  conv at w => intro r e; rhs; rw [west,l,a,tape]
  have g := Tap.shows (b:=true) h w
  rw [←run_add,Bool.true_and] at g
  rw [whenTap,whereTap,g]
  simp only [count,Fin.ext_iff,Fin.val_zero]
  simp only [show min (value u) 3=0 ↔ value u=0 by omega]

theorem only (i : Int) :
    altered p q u v (whenTap u) i≠run (board p q u v) (whenTap u) i ↔ i=whereTap u v := by
  rw [altered,if_neg (by omega),Nat.sub_self,run,changed,Tap.changed,←run_add]
  simp only [Wheel.Edit.flip,HiddenTile.Cascade.set,whenTap,whereTap]
  split <;> simp_all

theorem post (b : Bool) :
    execute (.s34::tail p q v) (Tap.target b)=execute (script p q [b] v) 0 := by
  rw [script,execute_append,execute_append,seam_same]
  have e : execute (stream shift [b]) 0=count (value [b]) := counted [b] 0
  rw [e,execute]
  have a : Op.s34.apply (Tap.target b)=count (value [b]) := by cases b <;> rfl
  rw [a]

theorem switched_signal (b : Bool) (l : value u=(!b).toNat) (t : Nat) :
    detector.fires (run (changed p q u v) t) ↔
    t+whenTap u=Dock.date (deadline u v) ∧ execute (script p q [b] v) 0=1 := by
  have g : execute (stream shift u) 0=Tap.start b := by
    have e : execute (stream shift u) 0=count (value u) := counted u 0
    rw [e,l];cases b <;> rfl
  have e := diagnostic 0 (stream shift u) (.s34::tail p q v) g t
  have m : stream shift u ++ .s34 :: .s34 :: tail p q v=script p q u v := by
    rw [script,List.append_assoc];rfl
  have a : (.s34 :: tail p q v).length+1=120*(v.length+2)+2 := remaining p q v
  rw [switched,m,total,a,width,post] at e
  exact e

variable (s r : Two.Config Q) (b : Bool)
  (l : value u=(!b).toNat) (fit : Fits p s u v) (other : Fits p r [b] v) (same : s.pc=r.pc)
include l fit other same

theorem causal (t : Nat) :
    (detector.fires (run (board p s.pc u v) t) ↔
       t=Dock.date (deadline u v) ∧ Two.stopped p (final p s)) ∧
    (detector.fires (altered p s.pc u v t) ↔
       t=Dock.date (deadline u v) ∧ Two.stopped p (final p r)) := by
  refine ⟨stopped p u v s fit t,?_⟩
  rw [altered]
  split
  · rename_i h
    rw [stopped p u v s fit]
    have a : whenTap u≤Dock.date (deadline u v) := by
      unfold whenTap ready Dock.date deadline HiddenTile.Turn.report
      omega
    simp [show t≠Dock.date (deadline u v) by omega]
  rename_i h
  rw [switched_signal p _ u v b l,same,verdict p r [b] v other,
    Nat.sub_add_cancel (by omega)]

end Rule30.LampStop.Octave.Three
