import Rule30.DrumPitchLogicSupply
import Rule30.PacketSpatialEncode

/-! Returning the entire western command stock after each positive
slot gives an ultimately periodic left half for a periodic program.
This works for any constant number of blocks per slot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Supply
open DrumMirror.Rail (shift shifted)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
open Penta
set_option Elab.async false

theorem advance (x : Row) (k s : Nat) (h : 0<s) :
    station x (k+s)=stepBy (release (Tern.frame x k)) (s-1) := by
  funext i
  rw [station,DrumMirror.Rail.shift,stepBy,Recurrent.frame,release,shifted]
  unfold Tern.frame
  rw [← run_add,Recurrent.translate,← run_add]
  congr 1 <;> omega

theorem returned (p : Script) (x : Row) (s d : Nat) (hs : 0<s) (hd : 0<d)
    (cycle : ∀j,p (j+d)=p j)
    (returns : ∀j,0<j → ∀i : Int,i<0 → station x (s*j) i=west p j i) :
    ∀i : Int,i<10-57*↑(s*(1+d):Nat) →
      Ruler.frame x (39*(s*(1+d))-17) i=Ruler.frame x (39*(s*1)-17) (i+↑(57*(s*d):Nat)) := by
  have same (j m : Nat) : tape p (j+d) m=tape p j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [tape,tape,show j+d+1=j+1+d by omega,ih,cycle]
  have eq := Nat.mul_add s 1 d
  intro i l
  let j := i-10+57*↑(s*(1+d):Nat)
  have neg : j<0 := by unfold j; omega
  have z := returns (1+d) (by omega) j neg
  have v := returns 1 (by decide) j neg
  rw [station,DrumMirror.Rail.shift,west,same 1] at z
  rw [station,DrumMirror.Rail.shift,west] at v
  rw [Ruler.frame,Ruler.frame,
    show i+↑(39*(s*(1+d))-17:Nat)=j-(7+18*↑(s*(1+d):Nat)) by unfold j; omega,
    show i+↑(57*(s*d):Nat)+↑(39*(s*1)-17:Nat)=j-(7+18*↑(s*1:Nat)) by unfold j; omega]
  exact z.trans v.symm

theorem periodic (p : Script) (x : Row) (s d : Nat) (hs : 0<s) (hd : 0<d)
    (cycle : ∀j,p (j+d)=p j)
    (returns : ∀j,0<j → ∀i : Int,i<0 → station x (s*j) i=west p j i) :
    eventuallyRepeats x := by
  have pos := Nat.mul_pos hs hd
  exact half_period _ _ (57*(s*d)) _ (by omega) (returned p x s d hs hd cycle returns)

theorem determined (p : Script) (x : Row) (s d : Nat) (hs : 0<s) (hd : 0<d)
    (cycle : ∀j,p (j+d)=p j)
    (returns : ∀j,0<j → ∀i : Int,i<0 → station x (s*j) i=west p j i) :
    Diagonal.Packets.Spatial.Determined x (-1-↑(57*(s*(1+d)):Nat)) (2*(39*(s*(1+d))-17)) := by
  have pos := Nat.mul_pos hs hd
  have eq := Nat.mul_add s 1 d
  apply Diagonal.Packets.Spatial.determines (d:=57*(s*d)) (s:=39*(s*1)-17) (by omega) (by omega)
  intro i l
  exact returned p x s d hs hd cycle returns i (by omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Supply
