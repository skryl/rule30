import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardBack

/-!
The last 96 ticks before the nominal time cross the regular field
and enter the normalizer. The first half uses its adjoining dormant
cells. The second half needs only the recurring seam.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open Packet (Has evolve agree)
open Zero (Pending)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4100

def upper := 0xfc43f1c43f10fc43
def pre (r : Nat) := history 68 Zero.idle upper r
def near (r : Nat) := Plan.Packed.join 1 68 (pre r) (Weighted.seam 0)
def first := Plan.Packed.join 1 92 (near 0) (Weighted.code 0)

theorem prep : agree 68 (Fold.mask >>> 52) (pre 96)=true := by decide +kernel
theorem front : ∀k : Fin 48,
    (evolve first k.val >>> (96-k.val)) % (2^14) ≠
      (LampStop.Borrow.Toggle.Probe.marker >>> 0) % (2^14) := by decide +kernel
theorem rear : ∀k : Fin 96,48≤k.val →
    (evolve (near (12*(k.val/12))) (k.val%12) >>> (96-k.val)) % (2^14) ≠
      (LampStop.Borrow.Toggle.Probe.marker >>> 0) % (2^14) := by decide +kernel

variable {x y : Row} {j : Int} {t T k n a b : Nat} {v : Bool}

theorem tiling (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row) :
    Pending (lane x y j T) (edge j T) (nominal T+wait n v) true :=
  (continued h d).east (fun _ z=>if_neg (by omega))

theorem primed (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (r : k≤96) :
    Has (frame (frame (lane x y j T) (nominal T-96)) k) (edge j T-92) 68 (pre k) := by
  have a := (launched (continued h d) (by unfold nominal;omega) (Port.target (edge j T) y)).1.1
  have q : Has (frame (lane x y j T) (nominal T-96+96)) (edge j T-92) 68
      (Fold.mask >>> 52) := by
    rw [show nominal T-96+96=nominal T by unfold nominal length;omega]
    intro i l
    change (Fold.mask >>> 52).testBit i=frame (Drive.board _ _ _ _) _ _
    rw [Nat.testBit_shiftRight,a _ (by omega)]
    unfold edge
    rw [show west j (length T)-144+↑(52+i:Nat)=west j (length T)-92+↑i by omega]
  rw [Ruler.add] at q
  apply back (q.replace (Nat.le_refl _) prep) _ r
  intro i l
  have b := (tiling h d y).1 ((nominal T-96)/12+i/12) (by unfold nominal length;omega)
  have u := Dial.advance (b:=2) b (i%12) (by omega)
  rw [←Ruler.add,show 12*((nominal T-96)/12+i/12)+i%12=nominal T-96+i by unfold nominal;omega] at u
  rw [←Ruler.add,show edge j T-92+↑(68:Nat)=edge j T-24 by omega]
  exact u

theorem placed (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (r : k≤96) (l : 12∣k) :
    Has (frame (frame (lane x y j T) (nominal T-96)) k) (edge j T-92) 92 (near k) := by
  refine (primed h d y r).append (m:=24) (b:=Weighted.seam 0) ?_
  have a := (tiling h d y).1 ((nominal T-96+k)/12) (by unfold nominal length;omega)
  rw [show 12*((nominal T-96+k)/12)=nominal T-96+k by unfold nominal;omega] at a
  rw [←Ruler.add,show edge j T-92+↑(68:Nat)=edge j T-24 by omega]
  exact a

theorem padded (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row) :
    Has (frame (lane x y j T) (nominal T-96)) (edge j T-92) 178 first := by
  have u := placed h d y (k:=0) (by omega) (by omega)
  rw [Ruler.origin] at u
  refine u.append (m:=86) (b:=Weighted.code 0) ?_
  intro i l
  rw [runup h d y _ (by omega) (by omega),field]
  rw [show ((edge j T-92+↑(92:Nat)+↑i-j)%326).toNat=i by unfold edge west;omega]

theorem approach (h : Pending x j (T+wait n v) true) (d : 12∣T) (y : Row)
    (l : k<96) :
    Quiet (frame (lane x y j T) (nominal T-96+k)) (edge j T+4-↑k) := by
  rw [Ruler.add]
  by_cases r : k<48
  · have u := Dial.advance (b:=178-2*k) (padded h d y) k (by omega)
    exact mismatch (d:=96-k) (e:=0) u (by omega) (by omega) (by omega) (front ⟨k,r⟩)
  have u := Dial.advance (b:=92-2*(k%12)) (placed h d y (k:=12*(k/12))
    (by omega) (by omega)) (k%12) (by omega)
  rw [←Ruler.add,show 12*(k/12)+k%12=k by omega] at u
  exact mismatch (d:=96-k) (e:=0) u (by omega) (by omega) (by omega) (rear ⟨k,l⟩ (by dsimp;omega))

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
