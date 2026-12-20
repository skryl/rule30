import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardEnd

/-!
A parallel moving register and stationary controller can share
one generated decision. At normalized age 42 the five sites hold
x₄ x₃ x₂ x₁ x₀ = 0 1 1 0 u in west-to-east order. At age 44 the
new westernmost bit x₄ is u with a common western continuation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has trit evolve agree)
open Weighted (chunk)
open Zero (Pending)
set_option maxHeartbeats 1900000
set_option maxRecDepth 5200

def drive (t : Nat) :=
  (0xa2b4aaaab3c.testBit t).toNat + 2*(0x52ccd6aaca2.testBit t).toNat
def seed := 0x133929aebfc48
def stock (l v : Bool) := Plan.Packed.join 1 53 seed (Parity.phase l v)
def target (j : Int) (y : Row) : Row := fun i=>
  if i<j-197 then Zero.rewind drive (j-197) 44 y i else seed.testBit (i-(j-197)).toNat
def mount (x y : Row) (j : Int) (T : Nat) := Drive.board x (target j y) j T
def answer (n : Nat) (v : Bool) := !(decide (n=0) && !v)
def five (b : Bool) := 6+16*b.toNat

theorem shared : ∀l v : Bool,∀k : Fin 44,
    let u := chunk 69 (stock l v) (k.val/3)
    2+2*(k.val%3)≤u.1 ∧ agree 2 (evolve u.2 (k.val%3)) (drive k.val)=true := by decide +kernel

theorem endBit : ∀l v : Bool,
    let u := chunk 69 (stock l v) 14
    5≤u.1 ∧ agree 5 u.2 (five (!(l && !v)))=true := by decide +kernel
theorem copy : ∀b : Bool,(evolve (five b) 2).testBit 0=b := by decide +kernel

variable {x y : Row} {j : Int} {T n : Nat} {l v : Bool}

theorem restore (h : Has x (j-197) 69 (stock l v))
    (z : Below x (Zero.rewind drive (j-197) 44 y) (j-197)) :
    Has (frame x 42) (j-197) 5 (five (!(l && !v))) ∧
    Below (frame x 44) y (j-197) ∧ frame x 44 (j-197)=(!(l && !v)) := by
  obtain ⟨f,g⟩ := endBit l v
  have q := (clip h 14 (by omega)).replace f g
  rw [show 3*14=42 by rfl] at q
  refine ⟨q,Zero.restored z ?_,?_⟩
  · intro k a
    obtain ⟨w,u⟩ := shared l v ⟨k,a⟩
    have e := Dial.advance (b:=2) (clip h (k/3) (by dsimp at w;omega)) (k%3) w
    rw [←Ruler.add,show 3*(k/3)+k%3=k by omega] at e
    exact e.replace (Nat.le_refl _) u
  have a := Dial.advance (b:=1) q 2 (by decide) 0 (by decide)
  rw [←Ruler.add,show 42+2=44 by rfl,show j-197+↑(0:Nat)=j-197 by omega,copy] at a
  exact a.symm

def Ready (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  At x j n v ∧ Has (frame x 102) (j-197) 53 seed

theorem prepared (u : At x j n v)
    (g : Below x (Drive.target (target j y) j) (j-24)) :
    Ready x j n v ∧ Below (frame x 102) (Zero.rewind drive (j-197) 44 y) (j-197) := by
  have q : Below (frame x 102) (target j y) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [g _ (by omega),Drive.target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  refine ⟨⟨u,?_⟩,?_⟩
  · intro i r
    rw [q _ (by omega),target,if_neg (by omega),show (j-197+↑i-(j-197)).toNat=i by omega]
  intro i l
  rw [q _ (by omega),target,if_pos l]

theorem Ready.enter (h : Ready x j n v) :
    Has (frame x 102) (j-197) 69 (stock (decide (n=0)) v) := by
  refine h.2.append (m:=16) (b:=Parity.phase (decide (n=0)) v) ?_
  rw [show j-197+↑(53:Nat)=j-144 by omega,Parity.phase]
  split
  next e =>
    rw [decide_eq_true_eq] at e
    subst n
    exact h.1.output
  next e =>
    rw [decide_eq_true_eq] at e
    exact h.1.before (k:=0) (by omega)

theorem release (h : Pending x j (T+wait n v) true) (a : 12∣T) (y : Row) :
    let z := frame (mount x y j T) T
    Ready z j n v ∧ Has (frame z 144) (j-197) 5 (five (answer n v)) ∧
    Below (frame z 146) y (j-197) ∧ frame z 146 (j-197)=answer n v := by
  obtain ⟨u,g⟩ := launched h a (target j y)
  obtain ⟨w,r⟩ := prepared u g
  have q := restore w.enter r
  rw [←Ruler.add _ 102 42,←Ruler.add _ 102 44,show 102+42=144 by rfl,show 102+44=146 by rfl] at q
  exact ⟨w,q⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
