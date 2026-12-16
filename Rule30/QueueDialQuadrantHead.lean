import Rule30.QueueDialQuadrantPath

/-! Raw voltages at all intervening retry times. Every local delay is specified from the clock calibration and the rank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n k : Nat)

def interval := Bearing.wait (meter p w) n+2^(3*n+3)*k
def delay := (meter p w).P*interval p w n k
def atTime := instant p w n+delay p w n k
def atCell := Bearing.ray p w n+↑(atTime p w n k)

theorem resonance :
    ∃a,start p w n=Bearing.openAt p w n+2^(3*n+3)*a := by
  let L := Bearing.openAt p w n
  refine ⟨(body (flow p w n)+1)*(125+1001*L),?_⟩
  rw [start,extra]
  have r : Bearing.openAt p w n=2^(3*n)*(body (flow p w n)+1) := formula ..
  unfold L
  rw [r,Nat.pow_add,show 2^3=8 from rfl]
  ac_rfl

theorem echo :
    ∃a,k≤a ∧ atTime p w n k=Bearing.stamp p w n a := by
  obtain ⟨u,z⟩ := resonance p w n
  refine ⟨u+k,by omega,?_⟩
  rw [atTime,instant,z,delay,interval,Bearing.stamp,Bearing.hour,Bearing.start,
    Bearing.step,Nat.pow_add 2 (Bearing.level p w),←Bearing.power]
  have y : (Bearing.east p w).P=(meter p w).P := rfl
  rw [y]
  simp only [Nat.mul_add,Nat.mul_assoc];omega

theorem raw (l : flow p w n≠[]) :
    run (bed p w) (atTime p w n k) (atCell p w n k)=true ↔
      (flow p w n).head?=some true := by
  obtain ⟨a,_,e⟩ := echo p w n k
  rw [atCell,e]
  exact Bearing.head p w n l a

theorem localRead (l : flow p w n≠[]) :
    run (opening p w n) (delay p w n k)
        (Bearing.ray p w n+↑(delay p w n k))=true ↔
      (flow p w n).head?=some true := by
  rw [physical,←raw p w n k l,atCell,atTime]
  exact iff_of_eq (congrArg (·=true) (congrFun (Ruler.add (bed p w) (instant p w n)
    (delay p w n k)) (Bearing.ray p w n)).symm)

theorem coordinates (h : 200≤k) :
    (↑(atTime p w n k):Int)<2*atCell p w n k ∧ atCell p w n k<↑(atTime p w n k) := by
  have a := Bearing.low p w (3*n+1)
  have b : Bearing.ray p w n<0 := a
  have d : 0<(meter p w).P*2^(3*n+1) := Nat.mul_pos (meter p w).positive (Nat.two_pow_pos _)
  have f := Bearing.band p w (3*n+1)
  have u (t : Int) : 0≤Flare.probe t := by
    unfold Flare.probe
    repeat' first | split | omega
  have l : 800*((meter p w).P*2^(3*n+1))≤atTime p w n k := by
    have z := Nat.mul_le_mul_left ((meter p w).P*2^(3*n+1)*4) h
    rw [atTime,delay,interval,Nat.mul_add,show 3*n+3=3*n+1+2 by omega,Nat.pow_add _ _ 2,
      show 2^2=4 from rfl,←Nat.mul_assoc (meter p w).P _ k,←Nat.mul_assoc (meter p w).P _ 4]
    omega
  unfold Flare.inspect at f
  have c := u ((40*↑((meter p w).P*2^(3*n+1):Nat))%143)
  change _<2*(Bearing.ray p w n+↑(atTime p w n k)) ∧ _
  unfold Bearing.ray Bearing.pin at *
  unfold atCell Bearing.ray Bearing.pin
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
