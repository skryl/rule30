import Rule30.DoubleRelayBobbinTrackQuietAnchorForkSeed

/-! A western bit can be changed at any cable tick.
Any eastern register edit at the same tick leaves the
stationary decision unchanged, even arbitrarily far east. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def hit (z : Row) (i : Int) (a : Bool) : Row :=
  fun j => if j=i then z j ^^ a else z j
def toggle (x i : Nat) (a : Bool) := if a then x ^^^ (2^i) else x

theorem at_site (z : Row) (i : Int) (a : Bool) : hit z i a i=(z i ^^ a) := if_pos rfl

theorem swap (z : Row) (i : Int) : hit z i false=z := by
  funext j
  simp [hit]

theorem toggle_bit (x i : Nat) (a : Bool) : (toggle x i a).testBit 0=
    (x.testBit 0 ^^ (if i=0 then a else false)) := by
  cases a <;> simp [toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  exact (by decide : ∀x y : Bool,(x==y)= !(x ^^ y)) _ _

theorem splice (b d x i : Nat) (a : Bool) :
    hit (cable b d x) (tip b d+↑i) a=cable b d (toggle x i a) := by
  funext j
  let p := Motion.width (cmd d)+Motion.distance b
  have e : j=tip b d+↑i ↔ j=↑p+1+↑i := Iff.rfl
  rw [hit,flat,flat,FeedRail.shift,FeedRail.shift,build,build]
  by_cases s : j≤↑p
  · rw [if_neg (mt e.mp (by omega)),if_pos (show j-(↑p:Int)≤0 by omega),
      if_pos (show j-(↑p:Int)≤0 by omega)]
  have u : ¬j-(↑p:Int)≤0 := by omega
  rw [if_neg u,if_neg u]
  have r : i=(j-↑p-1).toNat ↔ j=tip b d+↑i := by rw [e];omega
  cases a
  · simp [toggle]
  simp only [toggle,if_true,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rename_i h
    rw [decide_eq_true (r.mpr h)]
  next h =>
    rw [decide_eq_false (mt r.mp h),Bool.xor_false]

def left (n d j : Nat) : Int := source n d+↑n-↑j
def right (n d j : Nat) : Int := source n d+↑n+↑j

theorem left_tip {j d : Nat} (n : Nat) (l : j≤d) :
    left n d j=tip (budget n d) (d-j) := by
  rw [left,align,tip,tip,(size _).1,(size _).1]
  omega

theorem arrive {j d : Nat} (n x : Nat) (l : j≤d) :
    run (row n d x) (n+j)=cable (budget n d) (d-j) (track (walk x n) j) := by
  rw [run_add,launch,←moves,Nat.add_sub_of_le l]

theorem west_bit {j d : Nat} (n x : Nat) (l : j≤d) :
    run (row n d x) (n+j) (left n d j)=(walk x n).testBit 0 := by
  rw [arrive n x l,left_tip n l,bit,(retain _ _).2]

theorem east_bit (n d x j : Nat) :
    run (row n d x) (n+j) (right n d j)=(walk x (n+j)).testBit 0 := by
  rw [right,show source n d+↑n+↑j=source n d+↑(0:Nat)+↑(n+j:Nat) by omega,upper]

def pair (n d x j i : Nat) (a b : Bool) : Row :=
  let k := left n d j
  hit (hit (run (row n d x) (n+j)) k a) (k+↑i) b

theorem switched {j d : Nat} (n x i : Nat) (a b : Bool) (l : j≤d) :
    Report (pair n d x j i a b) (due n d-(n+j))
      ((walk x n).testBit 0 ^^ a ^^ (if i=0 then b else false)) := by
  dsimp only [pair]
  rw [arrive n x l,left_tip n l]
  have g := splice (budget n d) (d-j) (track (walk x n) j) 0 a
  rw [Int.natCast_zero,Int.add_zero] at g
  rw [g,splice]
  have e := reads (budget n d) (d-j) (toggle (toggle (track (walk x n) j) 0 a) i b)
    (by unfold budget;omega)
  rw [toggle_bit,toggle_bit,if_pos rfl,(retain _ _).2] at e
  rw [show due n d-(n+j)=waitFor (budget n d) (d-j) by unfold due waitFor;omega]
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
