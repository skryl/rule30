import Rule30.Ruler

/-!
A period-17 clock in the rightward frame. The two 26-ray tiles can be
mixed in any order. A boundary exposes the same effective pair on both
tiles at every tick. A signal from above will later release the stored bit.
-/
namespace Rule30.HiddenTile

open Ruler (frame)

def tile (b : Bool) : Nat := if b then 0x2ca53f4 else 0x1ca53f4

def tick (p : Nat) := p ^^^ ((p >>> 1) ||| (p >>> 2))

theorem tick_bit (p i : Nat) : (tick p).testBit i =
    localRule (p.testBit i) (p.testBit (i+1)) (p.testBit (i+2)) := by
  simp only [tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.add_comm 1 i, Nat.add_comm 2 i, localRule]

theorem advance (x : Row) (t : Nat) (i : Int) :
    frame x (t+1) i = localRule (frame x t i) (frame x t (i+1)) (frame x t (i+2)) := by
  simp only [frame, run, step, Int.natCast_succ]
  rw [show i+(↑t+1)-1=i+↑t by omega, show i+(↑t+1)=i+1+↑t by omega,
    show i+1+↑t+1=i+2+↑t by omega]

def orbit (b : Bool) : Nat → Nat
  | 0 => tile b
  | n+1 =>
    let p := orbit b n
    tick (p + 2^26 * (p%4)) % 2^26

def clock (b : Bool) (t : Nat) := orbit b (t%17)

def lane (b : Bool) (t : Nat) (i : Int) :=
  (clock b t).testBit (i%26).toNat

def window (a b : Bool) (t i : Nat) : Bool :=
  if i < 26 then (clock a t).testBit i else (clock b t).testBit (i-26)

set_option maxHeartbeats 5000000 in
theorem switches : ∀ a b, ∀ t : Fin 17, ∀ i : Fin 26,
    (clock a (t.val+1)).testBit i.val =
    localRule (window a b t.val i.val) (window a b t.val (i.val+1))
      (window a b t.val (i.val+2)) := by
  decide +kernel

theorem clock_mod (b : Bool) (t : Nat) : clock b (t%17) = clock b t := by
  simp [clock]

theorem clock_succ (b : Bool) (t : Nat) : clock b (t%17+1) = clock b (t+1) := by
  unfold clock
  rw [show (t%17+1)%17=(t+1)%17 by omega]

/-- All tile labels remain hidden on their low sides under the idle clock. -/
def braid (labels : Int → Bool) (t : Nat) : Row :=
  fun i => lane (labels (i/26)) t i

private theorem aligned (f : Int → Bool) (t : Nat) (i : Int) (k : Nat) (hk : k ≤ 2) :
    braid f t (i+↑k) = window (f (i/26)) (f (i/26+1)) (t%17) ((i%26).toNat+k) := by
  unfold braid lane window
  rw [clock_mod,clock_mod]
  split
  · rw [show (i+↑k)/26=i/26 by omega,show ((i+↑k)%26).toNat=(i%26).toNat+k by omega]
  · rw [show (i+↑k)/26=i/26+1 by omega,
      show ((i+↑k)%26).toNat=(i%26).toNat+k-26 by omega]

theorem idle (labels : Int → Bool) (t : Nat) : frame (braid labels 0) t=braid labels t := by
  induction t with
  | zero => exact Ruler.origin _
  | succ t ih =>
    funext i
    rw [advance,ih]
    have z := switches (labels (i/26)) (labels (i/26+1)) ⟨t%17,by omega⟩
      ⟨(i%26).toNat,by omega⟩
    dsimp only at z
    rw [clock_succ,← aligned labels t i 1 (by decide), ← aligned labels t i 2 (by decide)] at z
    have a := aligned labels t i 0 (by decide)
    simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero] at a
    rw [←a] at z
    exact z.symm

theorem quiet (f g : Int → Bool) (r : Int) (h : ∀ i<r, f i=g i) (t : Nat) :
    ∀ i<26*r, frame (braid f 0) t i=frame (braid g 0) t i := by
  intro i hi
  rw [idle,idle,braid,braid,h _ (by omega)]

theorem repeats (f : Int → Bool) (t : Nat) : frame (braid f 0) (17*t)=braid f 0 := by
  rw [idle]
  funext i
  simp [braid,lane,clock]

theorem lane_next (t : Nat) (i : Int) :
    lane false (t+1) i = localRule (lane false t i) (lane false t (i+1)) (lane false t (i+2)) := by
  have z := advance (braid (fun _ => false) 0) t i
  rw [idle,idle] at z
  exact z

end Rule30.HiddenTile
