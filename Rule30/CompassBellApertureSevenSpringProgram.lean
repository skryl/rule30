import Rule30.CompassBellApertureSevenRippleSocket
import Rule30.WatchMotionLoop

/-!
A repeating source of Twist instructions. Each slot shifts the
frame 75 sites to the west. Its duration is 280 ordinary Rule 30
ticks. The fixed point for a whole period uses Motion.Loop.
-/
namespace Rule30.Watched.Control.Seven.Edge.Spring
open FeedRail
open Twist (Command glyph half)

def load (g : Command) : Motion.Program :=
  [.push 30 (glyph g), .push 15 brick, .push 15 brick, .push 15 brick]
def slot (g : Command) := load g ++ tour 40

private theorem recorded {k x y : Nat} (h : Gap (row x) (7*k) (row y)) :
    Motion.legal (tour k) x=true ∧ Motion.result (tour k) x=y := by
  induction k generalizing x with
  | zero =>
    refine ⟨rfl,?_⟩
    change x=y
    apply Nat.eq_of_testBit_eq
    intro i
    exact (right 0 x i).symm.trans
      ((congrFun (show row x=row y from h.eq) (1+(i:Int))).trans (right 0 y i))
  | succ k ih =>
    have f : x.testBit 0=false := Bool.eq_false_iff.mpr fun e =>
      h.silent 0 (by omega) ((gate x).mpr e)
    have p : Gap (row (update x)) (7*k) (row y) := by
      rw [←(pulse f).eq]
      constructor
      · rw [←run_add,show 7+7*k=7*(k+1) by omega,h.eq]
      intro i u
      rw [←run_add]
      exact h.silent _ (by omega)
    obtain ⟨u,v⟩ := ih p
    change ((!x.testBit 0) && Motion.legal (tour k) (update x))=true ∧ _
    exact ⟨by rw [f,u];rfl,v⟩

theorem valid {x : Nat} (h : Onward x) (g : Command) (b : Bool) :
    Motion.legal (slot g) (half b x)=true ∧
    ∃ y,Onward y ∧ Motion.result (slot g) (half b x)=half (Twist.next g b) y := by
  obtain ⟨y,w,v⟩ := Twist.advance g b h
  obtain ⟨p,q⟩ := recorded (k:=40) v
  obtain ⟨_,_,_,s,t⟩ := Motion.join (load g) (tour 40) alternating (half b x)
  rw [slot,s,t,Bool.and_eq_true]
  exact ⟨⟨rfl,p⟩,y,w,q⟩

private theorem tape (k : Nat) (r : Rail) :
    Motion.compile (tour k) r=delayRail r 0 (7*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tour,(Motion.join _ _ _ 0).2.2.1,ih,Nat.mul_succ,Nat.add_comm,
      Rotor.splitRail (d:=7) (by decide)]
    rfl

theorem plugged (r : Rail) (x : Nat) : paste r (row x)=build r x := by
  funext i
  simp only [paste,row,state,build]
  split <;> rfl

set_option maxRecDepth 4096

theorem placed (r : Rail) (g : Command) (b : Bool) (x : Nat) :
    shift 75 (build (Motion.compile (slot g) r) (half b x))=
      paste (delayRail r 0 280) (row (train 3 (Twist.window g b x))) := by
  have l : Motion.legal (load g) (half b x)=true := rfl
  have v := Motion.part l (tour 40) r
  rw [Motion.start,Motion.start,
    show Motion.width (tour 40)=0 by decide +kernel, shift_zero,
    show Motion.width (load g++tour 40)=75 by rfl,
    show Motion.time (load g)=0 by rfl,run,tape] at v
  rw [plugged]
  exact v

theorem step {x : Nat} (h : Onward x) (r : Rail) (g : Command) (b : Bool) :
    ∃ y,Onward y ∧
      Gap (shift 75 (build (Motion.compile (slot g) r) (half b x))) 280
        (build r (half (Twist.next g b) y)) := by
  obtain ⟨y,w,v⟩ := Twist.advance g b h
  refine ⟨y,w,?_⟩
  rw [placed,←plugged,←v.eq]
  exact prelude _ (d:=0) (fun _ t => left _ _ t) v.silent

end Rule30.Watched.Control.Seven.Edge.Spring
