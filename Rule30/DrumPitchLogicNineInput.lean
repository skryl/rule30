import Rule30.DrumPitchLogicNineLine
import Rule30.DrumPitchLogicNineRay
import Rule30.PentaTollEyeInput

/-! The western program fixes both exterior periods. A finite packet,
six eastern cells per initial slot, supplies the desired raw stream
at all dates. Only the copy from the moving samples is assisted. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Diagonal.Packets.Spatial (Determined encode)
open Penta.Toll
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def base (p : Plan) (d : Nat) :=
  Diagonal.Packets.Spatial.encode (seed p) (57*(54*(1+d))) (2*(39*(54*(1+d))-17)) 5
    (fun _ => seed p)

def zeros : Period := ⟨[false],by decide⟩

def stockRow (p : Plan) (d : Nat) := Eye.appendInput (base p d) zeros

theorem west (p : Plan) (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j) :
    (base p d).row []=seed p := by
  have h := Supply.determined (script p) (seed p) 54 d (by decide) hd
    (fun j => by rw [script,script,cycle]) (fun j l i a =>
      (previous p j l (-i).toNat).tape i (by
        have z := Supply.enough _ (positive p) j (-i).toNat; omega) a)
  exact h.encoded (m:=5) (f:=fun _ => seed p) [] (fun _ _ => rfl) (blank p)

theorem endAt (p : Plan) (d : Nat) :
    (base p d).start []+↑((base p d).data []).length=5 := by
  simp only [base,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

def fill (p : Plan) (v : Nat → Bool) (n : Nat) := eastRay.write (seed p) v 1 n
def payload (p : Plan) (v : Nat → Bool) (n : Nat) :=
  List.ofFn (fun i : Fin (6*n) => fill p v n (5+i.val))

theorem startAt (p : Plan) (v : Nat → Bool) (n : Nat) (i : Int) (a : i<5) :
    fill p v n i=seed p i :=
  eastRay.outside _ _ _ _ _ (.inl (by simp only [Diagonal.Packets.Ray.edge,eastRay];omega))

theorem loaded (p : Plan) (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j)
    (v : Nat → Bool) (n : Nat) :
    (stockRow p d).row (payload p v n)=fill p v n := by
  funext i
  by_cases a : i<5
  · rw [stockRow,Eye.appendInput_left _ _ _ _ (by rw [endAt];exact a),
      west p d hd cycle,startAt _ _ _ _ a]
  let j := (i-5).toNat
  have e : i=5+↑j := by unfold j;omega
  have b := Eye.appendInput_right (base p d) zeros (payload p v n) j
  rw [endAt,←e] at b
  rw [stockRow,b]
  simp only [payload,List.length_ofFn,List.getElem_ofFn]
  split
  · rw [e]
  · rw [fill,eastRay.outside _ _ _ _ _ (.inr (by simp only [Diagonal.Packets.Ray.edge,eastRay]; omega)),blank _ _ (by omega)]
    simp [zeros,Period.read]

theorem preload (p : Plan) (v : Nat → Bool) (n : Nat) (lo : v 0=false)
    (hi : ∀i,n<i → v i=false) : eastRay.read (fill p v n)=v := by
  funext j
  cases j with
  | zero =>
    rw [lo,sampleRay,Nat.mul_zero,run,show 570*(↑(0:Nat):Int)-1= -1 by decide,
      startAt _ _ _ _ (by decide)]
    exact (boot p).pins.1
  | succ j =>
    exact eastRay.inputs _ _ _ _ _ (by omega)
      (fun i l => blank p i (by simp only [Diagonal.Packets.Ray.edge,eastRay] at l;omega)) (fun i l => hi i (by omega))

def launch (x : Row) (d : Nat) (hd : 0<d) := playFrom x d hd (eastRay.read x)

theorem ready (p : Plan) (d : Nat) (hd : 0<d) (cycle : ∀j,p (j+d)=p j)
    (v : Nat → Bool) (n : Nat) (lo : v 0=false) (hi : ∀i,n<i → v i=false) :
    Line p d v (launch ((stockRow p d).row (payload p v n)) d hd) := by
  rw [loaded p d hd cycle,launch,preload p v n lo hi]
  exact actualFrom _ _ _ _ _ (startAt p v n)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
