import Rule30.TrackSpoolSpindleThreadBoundary

/-!
The same western boundary is obtained by leaving the input blank.
This permits the repeated-strip inverse to be used without guessing
the future data of the active computation.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Packet (Has)
open Rule30.Forward (Op packet)
set_option maxHeartbeats 5400000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600

variable {x : Row} {j : Int} {w : Nat → Op} {n : Nat}

theorem blank : Packet.agree 460 (Packet.evolve head 60) (target true)=true := by
  decide +kernel

theorem Ready.shadow (u : Ready x j w n []) (l : ∀r,j+549≤r → x r=false) : Quiet x j n := by
  let y : Row := fun i => if i<j+549 then x i else (letter false).testBit (i-(j+549)).toNat
  have a : Ready y j w n [] := by
    intro i s
    rw [show y (j+548-↑i)=x (j+548-↑i) by unfold y;rw [if_pos (by omega)]]
    exact u i s
  have m : Mounted y j false w n [] := a.live (by
    intro i s
    unfold y
    rw [if_neg (by omega),show (j+549+↑i-(j+549)).toNat=i by omega])
  have enter : Has x j 580 head := by
    intro i s
    by_cases f : i<549
    · have g := m.openGate.1 i f
      simpa only [y,if_pos (show j+↑i<j+549 by omega)] using g
    rw [l _ (by omega)]
    have z := congrArg (fun p : Nat => p.testBit i)
      (Nat.mod_eq_of_lt (by decide : head<2^549))
    dsimp only at z
    rw [Nat.testBit_mod_two_pow,decide_eq_false f,Bool.false_and] at z
    exact z.symm
  have ready : Has (frame x 60) j 460 (target true) := by
    intro i s
    rw [frame,show j+↑i+↑(60:Nat)=j+↑(60:Nat)+↑i by omega]
    exact (enter.after (m:=460) 60 (by decide)).replace (Nat.le_refl _) blank i s
  have g : boot (frame x 60) j true :=
    Has.split (n:=456) (m:=4) (a:=packet flip) (b:=Forward.state (!true)) ready
  have f : ∀r,r<j → frame x 60 r=frame y 60 r := by
    intro r d
    apply light_cone
    intro i _ b
    exact (if_pos (show i<j+549 by omega)).symm
  have s := m.chain n (by omega)
  rw [data,if_neg (by omega)] at s
  have p : Slot x (cut j (n+1)) hold := by
    intro r d
    have v := s r d
    change r<456 at d
    simpa only [y,if_pos (show cut j (n+1)+↑r<j+549 by unfold cut;omega)] using v
  have t := (m.go g f).1.shield g.2 (by rw [commands,data,if_neg (by omega)]) (Nat.le_refl _)
  rw [show cut (j+456) (n+2)=cut j (n+1) by unfold cut;omega] at t
  exact p.early.join (by decide) t

end Rule30.TrackSpool.Spindle.Thread
