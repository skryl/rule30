import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuard
import Rule30.LampStopBorrowToggleReadMark

/-!
The stationary probe never sees its 28-cell word in this dormant
field, at any spatial offset or on any of the twelve idle phases.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

def Quiet (x : Row) (j : Int) := ¬ Has x j 28 Probe.marker
def field (j : Int) : Row := fun i=>(Weighted.code 0).testBit ((i-j)%326).toNat
def pair := Plan.Packed.join 1 326 (Weighted.code 0) (Weighted.code 0)

variable {x y : Row} {j : Int} {n t k : Nat}

theorem exclude {b : Nat} (h : Has x j 28 b)
    (l : b % (2^28) ≠ Probe.marker % (2^28)) : Quiet x j := by
  intro e
  apply l
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases r : i<28
  · rw [h i r,e i r]
  simp [r]

theorem Quiet.copy (p : Quiet x j) (e : ∀i,j≤i → i<j+28 → y i=x i) :
    Quiet y j := by
  intro g
  exact p (fun i l=>(g i l).trans (e _ (by omega) (by omega)))

theorem stripe (j z : Int) (a : (z-j)%326=0) :
    Has (field j) z 326 (Weighted.code 0) := by
  intro i l
  rw [field,show ((z+↑i-j)%326).toNat=i by omega]

theorem double (j z : Int) (a : (z-j)%326=0) : Has (field j) z 652 pair :=
  (stripe j z a).append (stripe _ _ (by omega))

theorem stable : Packet.agree 326 (evolve pair 12) (Weighted.code 0)=true := by decide +kernel
theorem absent : ∀u : Fin 12,∀i : Fin 326,
    (evolve pair u.val >>> i.val) % (2^28) ≠ Probe.marker % (2^28) := by decide +kernel

theorem steady (j : Int) : frame (field j) 12=field j := by
  funext i
  let k := ((i-j)%326).toNat
  let z := i-↑k
  have a : (z-j)%326=0 := by unfold z k;omega
  have q := (Dial.advance (b:=326) (double j z a) 12 (by decide)).replace
    (Nat.le_refl _) stable
  have u := (q k (by unfold k;omega)).symm.trans (stripe j z a k (by unfold k;omega))
  rwa [show z+↑k=i by unfold z;omega] at u

theorem subperiod (j : Int) (t : Nat) : frame (field j) t=frame (field j) (t%12) := by
  have e (m : Nat) : frame (field j) (12*m)=field j := by
    induction m with
    | zero => rw [Nat.mul_zero,Ruler.origin]
    | succ m ih => rw [Nat.mul_succ,Ruler.add,ih,steady]
  have y := Ruler.add (field j) (12*(t/12)) (t%12)
  rw [show 12*(t/12)+t%12=t by omega,e] at y
  exact y

theorem clear (j i : Int) (t : Nat) : Quiet (frame (field j) t) i := by
  rw [subperiod]
  let k := ((i-j)%326).toNat
  let z := i-↑k
  have a : (z-j)%326=0 := by unfold z k;omega
  have u := Dial.advance (b:=354) (double j z a) (t%12) (by omega)
  apply exclude _ (absent ⟨t%12,by omega⟩ ⟨k,by unfold k;omega⟩)
  intro b l
  dsimp only
  rw [Nat.testBit_shiftRight,u _ (by unfold k;omega),show z+↑(k+b:Nat)=i+↑b by unfold z;omega]

theorem onboard (h : Tape x j (ops (n+1))) (i : Int)
    (l : west j (n+1)≤i) (u : i<j) : x i=field j i := by
  let k := ((j-1-i)/326).toNat
  have r : k≤n := by unfold k;unfold west at l;omega
  rw [split r] at h
  have z := cut (ops k) h
  rw [(score k).2.1,ops,List.replicate_succ,Tape] at z
  have q : Has x (west j k-326) 326 (Weighted.code 0) := z.1
  have g := q ((i-j)%326).toNat (by omega)
  rw [show west j k-326+↑((i-j)%326).toNat=i by unfold west k;omega] at g
  exact g.symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
