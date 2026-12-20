import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatEnd

/-!
Cut the heartbeat receiver at its release pin on the first visit.
All earlier border pairs are independent of the answer. Hence any
western half-line can be delivered alongside a one-cell zero test.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Port
open Ruler (frame)
open Packet (Has trit evolve agree)
open Weighted (chunk)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 5700

def drive (t : Nat) :=
  (0x354ab28b4cd.testBit t).toNat + 2*(0xd4aab4ccaa.testBit t).toNat
def seed := 0x133929aebfc5
def stock (l v : Bool) := Plan.Packed.join 1 49 seed (Parity.phase l v)
def target (j : Int) (y : Row) : Row := fun i=>
  if i<j-193 then Zero.rewind drive (j-193) 42 y i else seed.testBit (i-(j-193)).toNat
def mount (x y : Row) (j : Int) (T : Nat) := Drive.board x (target j y) j T

theorem shared : ∀l v : Bool,∀k : Fin 42,
    let u := chunk 65 (stock l v) (k.val/3)
    2+2*(k.val%3)≤u.1 ∧ agree 2 (evolve u.2 (k.val%3)) (drive k.val)=true := by decide +kernel

theorem endBit : ∀l v : Bool,
    let u := chunk 65 (stock l v) 14
    0<u.1 ∧ u.2.testBit 0=(l && !v) := by decide +kernel

variable {x y : Row} {j : Int} {T n : Nat} {l v : Bool}

theorem restore (h : Has x (j-193) 65 (stock l v))
    (z : Below x (Zero.rewind drive (j-193) 42 y) (j-193)) :
    Below (frame x 42) y (j-193) ∧ frame x 42 (j-193)=(l && !v) := by
  refine ⟨Zero.restored z ?_,?_⟩
  · intro k a
    obtain ⟨w,u⟩ := shared l v ⟨k,a⟩
    have q := Dial.advance (b:=2) (clip h (k/3) (by dsimp at w;omega)) (k%3) w
    rw [←Ruler.add,show 3*(k/3)+k%3=k by omega] at q
    exact q.replace (Nat.le_refl _) u
  obtain ⟨w,u⟩ := endBit l v
  rw [clip h 14 w 0 w,show j-193+↑(0:Nat)=j-193 by omega] at u
  exact u

theorem release (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    let z := frame (mount x y j T) (T+144)
    (∀i,i<j-193 → z i=y i) ∧ z (j-193)=(decide (n=0) && !v) := by
  obtain ⟨u,g⟩ := launched h a (target j y)
  let z := frame (mount x y j T) T
  have q : Below (frame z 102) (target j y) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [show z=frame (Drive.board x (target j y) j T) T by rfl,g _ (by omega),
        Drive.target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  have d : Has (frame z 102) (j-193) 49 seed := by
    intro i r
    rw [q _ (by omega),target,if_neg (by omega),show (j-193+↑i-(j-193)).toNat=i by omega]
  have p : Has (frame z 102) (j-193) 65 (stock (decide (n=0)) v) := by
    refine d.append (m:=16) (b:=Parity.phase (decide (n=0)) v) ?_
    rw [show j-193+↑(49:Nat)=j-144 by omega,Parity.phase]
    split
    next e =>
      rw [decide_eq_true_eq] at e
      subst n
      exact u.output
    next e =>
      rw [decide_eq_true_eq] at e
      exact u.before (k:=0) (by omega)
  have f := restore (y:=y) p (by
    intro i l
    rw [q _ (by omega),target,if_pos l])
  rw [←Ruler.add,show 102+42=144 by rfl] at f
  dsimp only
  rw [Ruler.add]
  exact f

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Port
