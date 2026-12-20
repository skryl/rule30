import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoRun

/-!
Replacing the terminal packet by ordinary periodic stock gives
a single header that updates and holds for unboundedly many polls.
The finite witness in the proof depends on k, the actual row does not.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600

def stock : Row := fun i =>
  if i<201 then (Weighted.seam 0).testBit (i-177).toNat
  else (Weighted.code Weighted.pad).testBit ((i-201).toNat%20)
def endless (s : Pulse.State) := patch stock s
def Running (z : Row) (s : Pulse.State) := ∀k,Read z k (exec s k)

variable {z : Row} {s : Pulse.State} {n : Nat} {i : Int}

theorem padsPrefix (h : Tape z (Dual.tap 201 n) (Dial.pads n++[.op 0]))
    (l : 201≤i) (u : i<Dual.tap 201 n) :
    z i=(Weighted.code Weighted.pad).testBit ((i-201).toNat%20) := by
  induction n with
  | zero => unfold Dual.tap at u;omega
  | succ n ih =>
    rw [Dial.pads,List.replicate_succ,List.cons_append,Tape,
      show Dial.size (.op Weighted.pad)=20 by rfl,
      show Dual.tap 201 (n+1)-↑(20:Nat)=Dual.tap 201 n by unfold Dual.tap;omega] at h
    by_cases a : i<Dual.tap 201 n
    · exact ih h.2 a
    have b : (i-201).toNat%20=(i-Dual.tap 201 n).toNat := by
      unfold Dual.tap at *;omega
    rw [b]
    have e := h.1 (i-Dual.tap 201 n).toNat (by unfold Dual.tap at *;omega)
    rw [show Dual.tap 201 n+↑(i-Dual.tap 201 n).toNat=i by omega] at e
    exact e.symm

theorem stockPrefix (n : Nat) (l : 177≤i) (u : i<Dual.tap 201 n) :
    stock i=Dual.train 201 n i := by
  rw [stock]
  split
  · have h := (Dual.delay 201 n).1 0 (by omega)
    rw [Nat.mul_zero,Ruler.origin] at h
    have q := h (i-177).toNat (by omega)
    rwa [show (201:Int)-24+↑(i-177).toNat=i by omega] at q
  exact (padsPrefix (Dual.emitted _ _).tape (by omega) u).symm

theorem common (s : Pulse.State) (n : Nat) (v : Bool) (l : i<Dual.tap 201 (pads n v)) :
    endless s i=board n v s i := by
  simp only [endless,board,patch]
  split
  · rfl
  split
  · rfl
  exact stockPrefix _ (by omega) l

theorem period (s : Pulse.State) :
    (∀i,i<4 → endless s i=false) ∧ ∀i,201≤i → endless s (i+20)=endless s i := by
  refine ⟨fun _ h=>if_pos h,?_⟩
  intro i l
  rw [endless,east _ _ _ (by omega),east _ _ _ (by omega),stock,stock,
    if_neg (by omega),if_neg (by omega),show (i+20-201).toNat%20=(i-201).toNat%20 by omega]

theorem infinite (s : Pulse.State) : Running (endless s) s := by
  intro k i r
  let n := 2*k+1
  have h := (live n false s).before (k:=k) (by unfold n; omega)
  rw [h _ r]
  symm
  apply light_cone
  intro j _ b
  exact common _ _ _ (by unfold Dual.tap pads;unfold n;unfold site time at *;omega)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
