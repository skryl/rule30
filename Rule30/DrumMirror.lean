import Rule30.EdgeTrain
import Rule30.Packet

/-! Three independent point writes on a −18/39 lane. Read one positive
cell on the same lane at triple spacing. This is a wire with input ports,
not a producer of those input bits. -/
namespace Rule30.DrumMirror
open EdgeTrain (put edit)
open Packet (Has)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

structure Pad where
  count : Nat
  lag : Nat
  bits : Nat

def site (k : Nat) : Int := -1-18*↑k
def stop (p : Pad) := p.lag+3*(p.count-1)
def left (p : Pad) := -1-57*(stop p : Int)
def width (p : Pad) (t : Nat) := 2*(39*stop p-t)+1

def start (p : Pad) (tail : Row) : Row := fun i =>
  if left p ≤ i ∧ i < left p+↑(width p 0) then p.bits.testBit (i-left p).toNat else tail i

def slot (p : Pad) (t : Nat) := (t%39 == 8 && t/39 < p.count)

def play (p : Pad) (w : Nat) (tail : Row) : Nat → Row
  | 0 => start p tail
  | t+1 =>
    let y := step (play p w tail t)
    if slot p (t+1) then put y (site ((t+1)/39)) (w.testBit ((t+1)/39)) else y

def offset (p : Pad) (t : Nat) := 57*(stop p-t/39)-t%39

def packed (p : Pad) (w : Nat) : Nat → Nat
  | 0 => p.bits
  | t+1 =>
    let z := Plan.Packed.update 1 (packed p w t)
    if slot p (t+1) then edit z (offset p (t+1)) (w.testBit ((t+1)/39)) else z

variable {x : Row} {a : Int} {n z : Nat} {p : Pad} {w t : Nat}

theorem replace (h : Has x a n z) (k : Nat) (b : Bool) :
    Has (put x (a+↑k) b) a n (edit z k b) := by
  intro j l
  rw [put,← h _ l,edit]
  by_cases g : k=j
  · subst k
    rw [if_pos rfl]
    split
    · assumption
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl,Bool.xor_true]
    cases b <;> cases e : z.testBit j <;> simp_all
  rw [if_neg (by omega : a+↑j≠a+↑k)]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false g,Bool.xor_false]

theorem place (h : t ≤ 39*stop p) :
    left p+↑t+↑(offset p t) = site (t/39) := by
  unfold left offset site
  omega

theorem tracking (tail : Row) (w : Nat) (h : t ≤ 39*stop p) :
    Has (play p w tail t) (left p+↑t) (width p t) (packed p w t) := by
  induction t with
  | zero =>
    intro i l
    rw [play,packed,start,Int.natCast_zero,Int.add_zero,if_pos (by omega),
      show (left p+↑i-left p).toNat=i by omega]
  | succ t ih =>
    have z := (ih (by omega)).after (m:=width p (t+1)) 1 (by unfold width;omega)
    rw [show left p+↑t+↑(1:Nat)=left p+↑(t+1:Nat) by omega] at z
    rw [play,packed]
    split
    · rw [← place h]
      exact replace z _ _
    exact z

theorem written (p : Pad) (w : Nat) (tail : Row) (i : Nat) (hi : i<p.count) :
    play p w tail (39*i+8) (site i)=w.testBit i := by
  have s : slot p (39*i+8)=true := by simp [slot,show (39*i+8)%39=8 by omega,
    show (39*i+8)/39=i by omega,hi]
  rw [show 39*i+8=(39*i+7)+1 by omega,play]
  rw [if_pos s,show (39*i+7+1)/39=i by omega,put,if_pos rfl]

def hit (p : Pad) (i : Nat) := 39*(p.lag+3*i)
def Valid (p : Pad) := ∀ w : Fin (2^p.count), ∀ i : Fin p.count,
  (packed p w.val (hit p i.val)).testBit (offset p (hit p i.val))=w.val.testBit i.val

theorem read (h : Valid p) (tail : Row) (w : Fin (2^p.count)) (i : Fin p.count) :
    play p w.val tail (39*(p.lag+3*i.val)) (site (p.lag+3*i.val))=w.val.testBit i.val := by
  have ht : hit p i.val ≤ 39*stop p := by unfold stop hit;omega
  have l : offset p (hit p i.val)<width p (hit p i.val) := by
    unfold offset width hit
    unfold hit at ht
    omega
  have g := tracking tail w.val ht _ l
  rw [place ht,show hit p i.val/39=p.lag+3*i.val by unfold hit;omega] at g
  exact g.symm.trans (h w i)

end Rule30.DrumMirror
