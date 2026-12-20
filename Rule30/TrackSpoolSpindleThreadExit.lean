import Rule30.TrackSpoolSpindleThreadRead

/-!
The final live register returns directly to the ordinary Spindle
X interface, including the complete remaining western program.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Rule30.Forward (Op)
set_option maxHeartbeats 4800000

def outlet : Part := ⟨16,8,0x366a,by decide,by decide⟩

theorem release : ∀b : Bool,∀u : Fin 16,
    (Quotient.Delay.Select.advance (2^16*(2^4*u.val+Forward.state b)+outlet.code) 8)%256=
      letter b := by
  decide +kernel

variable {x : Row} {j : Int} {w : Nat → Op} {b : Bool} {n : Nat} {ps : List Part}

theorem Register.exit (z : Register x j b) (s : StripPlan.Ready x j (outlet::ps)) :
    X (frame x 8) (j-16) b ∧ StripPlan.Ready (frame x 8) (j-16) ps := by
  have q : Strip x j 4 (Forward.state b) := fun r l => (z r l).symm
  obtain ⟨u,v⟩ := Burst.room q (by cases b <;> decide) 4
  have g := HiddenTile.Pace.join s.first v outlet.bound
  exact ⟨(Quotient.Delay.Select.steps g 8).trim (Nat.le_refl _) (release b u),
    s.again (by intro i l;change i+16<16 at l;omega)⟩

theorem Belt.transfer (h : Belt x j w (n+1)) (z : Register x j b) (y : w n=hold)
    (s : loaded x (cut j (n+1)) (312*(n+1)) (outlet::ps)) :
    let v := frame x (312*(n+1)+8)
    let p := cut j (n+1)-16
    X v p (folded b w (n+1)) ∧ StripPlan.Ready v p ps := by
  have a := s.ready (h.shield z y (Nat.le_refl _))
  have g := (h.visit z (Nat.le_refl _)).1.exit a
  rw [←Ruler.add] at g
  exact g

end Rule30.TrackSpool.Spindle.Thread
