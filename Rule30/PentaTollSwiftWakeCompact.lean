import Rule30.PentaTollSwiftWakeLineSeed

/-!
A smaller test of the repeated eastbound channel. Put n literal input
bits at −1 through −n and one eight-cell packet at zero, with both
tails blank. The first two emission ticks give the same NAND and XOR.
From tick 6 the n payload bits pass a single site on consecutive ticks.
Each station reads the entire stream again after a delay 2^(n+7).
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Compact
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def row (q b : Bool) (w : List Bool) : Row := fun i =>
  if i<0 then Line.bit w (-1-i).toNat else
    if i<8 then (Five.packet (Key.burst.addr (q,b))).testBit i.toNat else false

def lag (n : Nat) := 2^(n+7)
def base (n m : Nat) := lag n*m
def date (w : List Bool) (m j : Nat) := base w.length m+6+j
def place (w : List Bool) (m : Nat) : Int := ↑(base w.length m)+5
def wire (q b : Bool) (w : List Bool) (m j : Nat) :=
  run (row q b w) (date w m j) (place w m)

theorem finite (q b : Bool) (w : List Bool) (i : Int)
    (h : i< -↑w.length ∨ i≥8) : row q b w i=false := by
  rcases h with l|l
  · rw [row,if_pos (by omega),Line.bit,List.getElem?_eq_none (by omega)]
    rfl
  rw [row,if_neg (by omega),if_neg (by omega)]

theorem room (n : Nat) : n+6<lag n := by
  have e : n+7<2^(n+7) := Nat.lt_two_pow_self
  unfold lag
  omega

theorem restored (q b : Bool) (w : List Bool) :
    Rotor.Front.Pair.Compass.DoubleTape.Returns (row q b w) (-↑w.length) (lag w.length) := by
  have z : Clear (row q b w) 7 := fun i l => finite q b w i (.inr (by omega))
  have a : Rotor.Front.Pair.Compass.DoubleTape.Returns (row q b w) 7 1 := by
    intro i l
    by_cases e : i=7
    · subst i
      exact (dark z 1).1
    exact ((dark z 1).2 i (by omega)).trans (z i (by omega)).symm
  have g := a.deep (w.length+7)
  rw [Nat.one_mul,show (7:Int)-↑(w.length+7:Nat)= -↑w.length by omega] at g
  exact g

theorem reads (q b : Bool) (w : List Bool) (m t : Nat) (l : t≤w.length+5) :
    run (row q b w) (base w.length m+t) (place w m)=run (row q b w) t 5 := by
  have g := (restored q b w).repeatAt m t (5-t) (by omega)
  rw [Ruler.frame,Ruler.frame,show (5:Int)-↑t+↑(lag w.length*m+t:Nat)=place w m by
    unfold place base;omega,Int.sub_add_cancel] at g
  exact g

theorem gates (q b : Bool) (w : List Bool) (m : Nat) :
    run (row q b w) (base w.length m+1) (place w m)=(!(q && b)) ∧
    run (row q b w) (base w.length m+2) (place w m)=(q ^^ b) := by
  have a (t : Nat) (l : t≤2) : run (row q b w) t 5=run (seed q b) t 5 := by
    apply light_cone
    intro i u v
    rw [row,if_neg (by omega),if_pos (by omega),seed,install,if_neg (by omega),if_pos (by omega)]
  rw [reads q b w m 1 (by omega),reads q b w m 2 (by omega),a 1 (by decide),a 2 (by decide)]
  exact ⟨(layout q b).physical.1,(layout q b).physical.2.1⟩

variable {w : List Bool} {i j : Nat}

theorem allSent (l : i<w.length) (m j : Nat) :
    date w m i<date w (m+1) j := by
  have := room w.length
  unfold date base
  rw [Nat.mul_succ]
  omega

theorem copy (q b : Bool) (l : j<w.length) (m : Nat) :
    wire q b w m j=run (row q b w) (6+j) 5 := by
  rw [wire,date,Nat.add_assoc]
  exact reads q b w m (6+j) (by omega)

theorem reuse (q b : Bool) (l : j<w.length) (m : Nat) :
    wire q b w (m+1) j=wire q b w m j := by
  rw [copy q b l,copy q b l]

/-- The whole eastward path is sensitive. Flipping the transmitted bit
alone would change its arrival and the next output cell. -/
theorem sensitive (q b : Bool) (w : List Bool) (m j : Nat) {y : Row}
    (h : Rightmost y (run (row q b w) (date w m j)) (place w m)) (k : Nat) :
    Rightmost (run y (lag w.length+k)) (run (row q b w) (date w (m+1) j+k))
      (place w (m+1)+↑k) := by
  have g := h.after (lag w.length+k)
  rw [←run_add,show date w m j+(lag w.length+k)=date w (m+1) j+k by
    unfold date base;rw [Nat.mul_succ];omega,
    show place w m+↑(lag w.length+k:Nat)=place w (m+1)+↑k by
      unfold place base;rw [Nat.mul_succ];omega] at g
  exact g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Compact
