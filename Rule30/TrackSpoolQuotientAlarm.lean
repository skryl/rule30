import Rule30.TrackSpoolQuotientPhysical
import Rule30.TrackSpoolQuotientSource
import Rule30.LampStopOctaveAlarm

/-!
Complete one-order output and a fixed stationary detector on the
same orbit, for an arbitrary finite input marker array. The date
depends on the order parameters and length only. The row has a
fixed periodic left tail and a blank right tail.
-/
namespace Rule30.TrackSpool.Quotient
open LampStop
open LampStop.Octave (Op install steps origin limit)
open Grid.Revisit.PhaseCounter
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)

def judge (f : S → Bool) := Octave.compile (fun q => if f q then 1 else 0)

def setup (d : S) (a : Nat) (w : Tape) (f : S → Bool) :=
  script d a w ++ judge f

def slots (a n : Nat) := 8*n+23+18*((a+2)*n)+120
def time (a n : Nat) := 3552*slots a n+7003
def base (a n : Nat) := origin (time a n) (slots a n)
def board (d : S) (a : Nat) (w : Tape) (f : S → Bool) := install 0 (setup d a w f)
def bitmap (x : Row) (a n : Nat) := viewport x (base a n) a n

theorem fixed (d : S) (a : Nat) (w : Tape) (f : S → Bool) :
    (setup d a w f).length=slots a w.length := by
  rw [setup,List.length_append,layout,judge,Octave.size]
  rfl

theorem outside (d : S) (a : Nat) (w : Tape) (f : S → Bool) :
    let x := board d a w f
    Past x (limit (time a w.length) (slots a w.length)) ∧
    ∀r,base a w.length+305≤r → x r=false := by
  have g := Octave.outside 0 (setup d a w f)
  simp only [steps,fixed] at g
  exact g

theorem show_all (d : S) (a : Nat) (w : Tape) (f : S → Bool) :
    bitmap (board d a w f) a w.length=output d.val a w := by
  let v := setup d a w f
  obtain ⟨h,u⟩ := Octave.starts (Octave.west (steps v) v) (origin (steps v) v.length) 0
  change Octave.Edge (board d a w f) _ .a 0 at h
  change ∀r,r<origin (steps v) v.length → board d a w f r=Octave.west (steps v) v r at u
  have l : v.length=slots a w.length := fixed _ _ _ _
  have t : steps v=time a w.length := by rw [steps,l];rfl
  rw [t,l] at h
  simp only [Octave.west,t,l] at u
  unfold v at u
  simp only [setup,Octave.tape_append] at u
  exact output_read d a w h u

theorem detect (d : S) (a : Nat) (w : Tape) (f : S → Bool) (t : Nat) :
    detector.fires (run (board d a w f) t) ↔
      t=Dock.date (time a w.length) ∧ f (finished d.val w)=true := by
  rw [board,Octave.fires,steps,fixed,setup,Octave.execute_append,terminal,judge,Octave.correct]
  split <;> simp [time, *,show (0:S)≠1 by decide]

def no (x : Row) (a n : Nat) :=
  run x (3552*(8*n+23+18*((a+2)*n))) (origin (time a n) 120)

theorem at_exit (d : S) (a : Nat) (w : Tape) (f : S → Bool) :
    no (board d a w f) a w.length=decide (finished d.val w≠0) := by
  have h := (Octave.through 0 (script d a w) (judge f)).1
  have l : steps (script d a w ++ judge f)=time a w.length := by
    rw [steps,List.length_append,layout,judge,Octave.size]
    rfl
  have g : (judge f).length=120 := Octave.size _
  rw [terminal,l,layout,g] at h
  exact zero_read h

variable {Q : Type}

def divisor (u : Two.Quotient.Order Q) (r : u.d<7) : S := ⟨u.d,by omega⟩

theorem one (p : Two.Quotient.Program Q) (u : Two.Quotient.Order Q)
    (r : u.d<7) (w : Tape) :
    let x := board (divisor u r) u.a w (halt p u)
    let n := w.length
    (u.exit (!(no x u.a n)),(bitmap x u.a n).count true)=u.eval (w.count true) ∧
    (∀t,detector.fires (run x t) ↔
      t=Dock.date (time u.a n) ∧ Two.Quotient.done p (u.eval (w.count true))) := by
  dsimp only
  rw [show_all,at_exit,(by decide : ∀q : S, (!decide (q≠0))=decide (q=0))]
  refine ⟨order u r w,?_⟩
  intro t
  rw [detect]
  exact and_congr_right fun _ => stop p u r w

end Rule30.TrackSpool.Quotient
