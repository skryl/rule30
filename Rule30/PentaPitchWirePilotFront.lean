import Rule30.PentaPitchWirePilotMask
import Rule30.PentaPitchWireShape

/-! A pure forward Rule 30 row. At every sixth site to the west, the
first occurrences of the two fixed words are separated by eight ticks. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
open Rule30.Two.Feedback
open Recurrent Control Packet Plan.Packed Routing.Op
open Five.Dwell (profile)
set_option Elab.async false
set_option maxRecDepth 4096


theorem clearAll (late : Bool) {r : Nat} (u : r<13) {j : Int}
    (l : j< -842 ∨ j= -842 ∧ r<wait late) : ¬Has (run profile r) j 13 (key late) := by
  have west (n : Nat) : ∀i : Int,-(n:Int)≤i → i< -842 ∨ i= -842 ∧ r<wait late →
      ¬Has (run profile r) i 13 (key late) := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro i b h
      by_cases g : -13200+(r:Int)≤i
      · exact cleared late u g h
      intro a
      apply ih (i+12238) (by omega) (Or.inl (by omega))
      intro s v
      rw [a s v,show i+(s:Int)=i+12238+(s:Int)-12238 by omega,←translate]
      apply light_cone
      intro m _ hm
      rw [profile,if_pos (by omega),profile,if_pos (by omega),
        show m-12238-92=m-92-12238 by omega,Recurrent.periodic _ (by omega)]
  exact west (-j).toNat j (by omega) l

theorem turn {x : Row} (h : LeftEq x profile) : LeftEq (Recurrent.turn x) profile := by
  have a : LeftEq x ((Dense.cmd 140453).load profile) := fun i l => (h i l).trans ((Five.Dwell.rotations 1 i l).symm)
  have d := (readied (Dense.shielded (q:=140453) (by decide +kernel)) a).2
  intro i l
  have e := d i l
  change run x 13 (i+13-19)=profile i at e
  rw [show i+13-19=i-6 by omega] at e
  exact e

theorem moves {x : Row} (h : LeftEq x profile) (k : Nat) :
    LeftEq (Recurrent.frame x k) profile := by
  induction k with
  | zero => rwa [frame_zero]
  | succ k ih => rw [frame_step];exact turn ih

theorem west {x : Row} (h : LeftEq x profile) {r : Nat} (u : r<13)
    (v : Nat) (j : Int) (l : j≤ -820) :
    run x (13*v+r) (j-6*v)=run profile r j := by
  rw [run_add,←translate]
  apply light_cone
  intro i _ b
  exact moves h v i (by omega)

theorem reach {x : Row} (h : LeftEq x profile) (late : Bool) (m : Nat) :
    Has (run x (13*m+wait late)) (-842-6*m) 13 (key late) := by
  intro j l
  have e : wait late<13 := by cases late <;> decide
  rw [center late j l,show -842-6*(m:Int)+j= -842+(j:Int)-6*m by omega,west h e _ _ (by omega)]

theorem silent {x : Row} (h : LeftEq x profile) (late : Bool) (m : Nat)
    {t : Nat} (b : t<13*m+wait late) :
    ¬Has (run x t) (-842-6*m) 13 (key late) := by
  let v := t/13
  let r := t%13
  let i := -842-6*(m:Int)+6*v
  have a : wait late<13 := by cases late <;> decide
  have u : r<13 := by omega
  have l : i< -842 ∨ i= -842 ∧ r<wait late := by unfold i v r;omega
  intro e
  apply clearAll late u l
  intro j q
  rw [e j q,show t=13*v+r by omega,
    show -842-6*(m:Int)+(j:Int)=i+j-6*v by unfold i;omega,west h u _ _ (by omega)]

end Rule30.Penta.Pitch.Wire.Pilot
