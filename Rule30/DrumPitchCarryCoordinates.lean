import Rule30.DrumPitchCarryLive

/-! From moving register coordinates to literal Rule 30 sites. An eventually periodic policy suffices for a common ultimately periodic western tail. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Recurrent (translate)
open Penta (Digit)
open Rotor.Front.Pulse (eventuallyRepeats half_period)

def stage (x : Row) (k : Nat) : Row := fun i => run x (39*k) (i-12-18*(k:Int))

theorem location (p : Policy) (n : Nat) (q b : Bool) (tail : Row) (k : Nat) :
    stage (row p n q b tail) k=stepBy (base p n q b tail) k := by
  funext i
  rw [stage,row,shifted,stepBy,frame]
  congr 1 <;> omega

theorem translated (x : Row) (k : Nat) :
    stage x k=shift (run x (39*k)) (12+18*(k:Int)) := by
  funext i; rw [stage,shift];congr 1;omega

theorem rowStep (x : Row) (k : Nat) : stage x (k+1)=stepBy (stage x k) 1 := by
  funext i
  rw [stepBy,frame,translated x k,stage,shifted,← run_add]
  congr 1 <;> omega

theorem probeAt (x : Row) (k : Nat) : probe (stage x k)=Penta.Tern.lamp x k := by
  rw [probe,translated,shifted,← run_add,Penta.Tern.lamp]
  congr 1
  omega

theorem pinAt (x : Row) (k : Nat) : stage x k 11=Penta.Tern.pin x k := by
  rw [stage,Penta.Tern.pin,Penta.Tern.frame]
  congr 1

theorem display (x : Row) (k : Nat) (s : Digit) :
    Penta.Tern.holds x k s ↔ phaseAt (stage x k) s := by
  have e (j : Nat) : Penta.Tern.frame x k (0+j)=stage x k (12+j) := by
    rw [Penta.Tern.frame,stage]
    congr 1
    omega
  unfold Penta.Tern.holds phaseAt Packet.Has
  simp only [e]

theorem periodic (p : Policy) (n : Nat) (q b : Bool) (tail : Row)
    (a d : Nat) (hd : 0<d) (cycle : ∀j, a≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n q b tail) := by
  have same (j m : Nat) (l : a≤j) : tape p n (j+d) m=tape p n j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [tape,tape,cycle j l,show j+d+1=j+1+d by omega,ih _ (by omega)]
  have pos : 0<due n d := Nat.mul_pos (by unfold span;omega) hd
  have eq : due n (a+d)=due n a+due n d := by rw [due,Nat.mul_add];rfl
  apply half_period (39*due n (a+d)) (39*due n a) (57*due n d)
    (-12-57*(due n (a+d):Int)) (by omega)
  intro i l
  let j := i+12+57*(due n (a+d):Int)
  have neg : j<0 := by unfold j;omega
  have u := ((live p n q b tail).epoch (a+d)).left j neg
  have v := ((live p n q b tail).epoch a).left j neg
  rw [← location,stage,west,same a _ (Nat.le_refl _)] at u
  rw [← location,stage,west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*due n (a+d):Nat)=j-12-18*(due n (a+d):Int) by unfold j;omega,
    show i+↑(57*due n d:Nat)+↑(39*due n a:Nat)=j-12-18*(due n a:Int) by unfold j;omega]
  exact u.trans v.symm

theorem switched (x : Row) (k : Nat) :
    changed (stage x k)=shift (Penta.Tern.invert x k) (12+18*(k:Int)) := by
  funext i
  rw [changed,toggle,translated,shifted,← run_add,shift,Penta.Tern.invert,toggle]
  split <;> split <;> first | rfl | omega

theorem afterVeto (x : Row) (k d : Nat) :
    stepBy (reverse (stage x k)) d 11=
      run (Penta.Tern.invert x k) (31+39*d) (site (k+1+d)) := by
  rw [stepBy,frame]
  unfold reverse
  rw [translate,switched,← run_add,shifted,site]
  congr 1 <;> omega

end Rule30.DrumPitch.Carry
