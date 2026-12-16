import Rule30.DrumPitchSocketOrbit

/-! Every ultimately periodic control with a positive cut has an ultimately periodic western exterior. Changing either input preserves the entire exterior. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Rotor.Front.Pulse (eventuallyRepeats half_period)

theorem periodic (p : Policy) (n : Nat) (u : Data) (tail : Row)
    (a d : Nat) (ha : 0<a) (hd : 0<d) (cycle : ∀j,a≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n u tail) := by
  have same (j m : Nat) (l : a≤j) : tape p n (j+d) m=tape p n j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [tape,tape,show j+d+1=j+1+d by omega,ih _ (by omega)]
      simp only [slot,mode,lane,select,show j+d+1=j+1+d by omega,cycle j l,
        cycle (j+1) (by omega),if_neg (show j+d≠0 by omega),if_neg (show j≠0 by omega),
        if_neg (show j+1+d≠0 by omega),if_neg (show j+1≠0 by omega)]
  have pos : 0<due n d := Nat.mul_pos (by unfold blocks;omega) hd
  have eq : due n (a+d)=due n a+due n d := by rw [due,Nat.mul_add];rfl
  have room : 10≤due n a := by
    have z := Nat.le_mul_of_pos_right (blocks n) ha
    unfold due
    unfold blocks at *
    omega
  apply half_period (39*due n (a+d)-17) (39*due n a-17) (57*due n d)
    (10-57*(due n (a+d):Int)) (by omega)
  intro i l
  let j := i-10+57*(due n (a+d):Int)
  have neg : j<0 := by unfold j;omega
  have z := (previous p n u tail (a+d) (by omega)).left j neg
  have v := (previous p n u tail a ha).left j neg
  rw [station,shift,west,same a _ (Nat.le_refl _)] at z
  rw [station,shift,west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*due n (a+d)-17:Nat)=j-(7+18*(due n (a+d):Int)) by unfold j;omega,
    show i+↑(57*due n d:Nat)+↑(39*due n a-17:Nat)=j-(7+18*(due n a:Int)) by unfold j;omega]
  exact z.trans v.symm

theorem stock (R N : Nat) (u : Data) (tail : Row) :
    eventuallyRepeats (row (calendar R N) (depth R) u tail) :=
  periodic _ _ _ _ (secondDate R N) 20 (by unfold secondDate;omega) (by decide) (cycle R N)

end Rule30.DrumPitch.Carry.Duplex.Socket
