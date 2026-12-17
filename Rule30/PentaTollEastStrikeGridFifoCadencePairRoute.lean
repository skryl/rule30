import Rule30.PentaTollEastStrikeGridFifoCadencePair

/-! The reference readings precede each simultaneous pair. All pairs
move strictly east, and both rays can deliver to the same armed
pickup inside their common future cone. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 950

variable {P w : Word} {H : Prop} (a : Board P w) {i j : Nat}

def unit (k : Nat) := a.device.P*width k
def pin (k d : Nat) := a.device.tap (3*k+d)+↑(tick a k)
def reference (k n : Nat) := a.device.P*(base a.device k+width k*n)

theorem time (h : Latch.Emitter P w H) (k : Nat) :
    tick a k=a.tick k+unit a k*count (test a.device k) := by
  rw [tick,due,follows a h,offset,bias,←Nat.add_assoc,Nat.mul_add,unit,Nat.mul_assoc,
    ←Nat.add_assoc]
  rfl

theorem range (h : Latch.Emitter P w H) (k : Nat) :
    a.tick k+4*unit a k≤tick a k ∧ tick a k≤a.tick k+7*unit a k := by
  have b := bounds (test a.device k)
  rw [time a h, Nat.mul_comm (unit a k)]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ b.1) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ b.2) _⟩

theorem large (k : Nat) : 2147483648≤unit a k :=
  Nat.le_trans (TrackChime.Cycle.large P w) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem separation (k : Nat) : 2*a.R≤unit a k :=
  Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem calibrate (h : Latch.Emitter P w H) (k n : Nat) (g : n≤1) :
    test a.device k n=run a.x (reference a k n)
      (a.device.tap (3*k+26)+↑(reference a k n)) ∧
    reference a k n<tick a k := by
  refine ⟨rfl,?_⟩
  have b : Queue.launch (3*k) marker≤width k :=
    Nat.le_trans (Queue.range _ _).2 (Nat.pow_le_pow_right (by decide)
      (show Queue.limit (3*k) marker≤3*k+25 from Nat.le_succ _))
  have g₁ : width k*n≤width k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (width k) g
  have g₂ := Nat.mul_le_mul_left (width k) (bounds (test a.device k)).1
  have g₃ : 0<width k := Nat.two_pow_pos _
  rw [reference,base,tick,due,follows a h,offset]
  exact Nat.mul_lt_mul_of_pos_left (by omega) a.device.positive

theorem site (h : Latch.Emitter P w H) (k : Nat) :
    (a.tick k:Int)+↑(unit a k)≤pin a k 26 ∧ pin a k 26<pin a k 1 ∧
    pin a k 1≤(tick a k:Int)+↑a.d := by
  have lo := a.lower (3*k+26)
  rw [Nat.pow_succ 2 (3*k+25),←Nat.mul_assoc,
    show (TrackUniform.gate P w).P*2^(3*k+25)=unit a k by rfl] at lo
  have := a.upper (3*k+1)
  have := separation a k
  have := range a h k
  have := a.device.decreasing (show 3*k+1<3*k+26 by omega)
  unfold pin
  omega

theorem ordered (h : Latch.Emitter P w H) (l : i<j) :
    tick a i+3670016<tick a j ∧ pin a i 1<pin a j 26 := by
  have s : 8*unit a i≤unit a j := by
    unfold unit width
    rw [Nat.mul_left_comm 8,show 8=2^3 from rfl,←Nat.pow_add]
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := large a i
  have := separation a i
  have := a.width
  have := a.ordered h l
  have := range a h i
  have := range a h j
  have := site a h i
  have := site a h j
  omega

def slot (k : Nat) := 14*(tick a k/3670016+1)+5
def arrival (k : Nat) := 524288*slot a k+69108

theorem armed (k : Nat) : slot a k%14=5 := by unfold slot;omega

theorem next (h : Latch.Emitter P w H) (l : i<j) : slot a i<slot a j := by
  have := (ordered a h l).1
  unfold slot
  omega

theorem cone (h : Latch.Emitter P w H) (u : a.d≤8) (k : Nat) :
    let dt := (arrival a k:Int)-tick a k
    0<dt ∧ pin a k 1-dt<168 ∧ 168<pin a k 26+dt := by
  have := site a h k
  have := a.width
  have := separation a k
  have := range a h k
  have := large a k
  dsimp only [arrival,slot]
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter
