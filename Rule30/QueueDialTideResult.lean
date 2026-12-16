import Rule30.QueueDialTideTwin

/-! The intervention agrees on the entire upper half-line with the alternative head advanced by the same duration. It silences the station and destroys every later parse at its authentic address. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000


theorem suppressed (i j : Nat) :
    let u := joined i j
    (Depth.stop u → trial u (contact u) (cell u)=false) ∧ ∀t,¬double (column u) t := by
  intro u
  refine ⟨?_,(quiet i j).absent⟩
  intro h
  have l : enable u+28≤contact u := (enableDate i j).2.1
  have a : trial u (contact u) (cell u)≠observed u := (single i j (contact u) (by change enable u≤contact u;omega)).1
  rw [(literal i j).mpr h] at a
  exact Bool.eq_false_iff.mpr a

private theorem reject {c : Clock} {t n k m : Nat} {x : Row} {v w : Word}
    (q : c.E+t=age n w) (e : Rightmost x (c.row t) (c.tap k)) (h : k≤n) :
    ¬parse c m x n v=true := by
  intro g
  have a := (Coupler.Rank.shared q e g (by unfold Clock.tap;omega)
    (by unfold Binary.bits;omega : n+1≤Binary.bits c m n v)).mp (by rw [Binary.digit,Binary.digit])
  have := c.decreasing (by omega : k<n+1)
  omega

theorem rejected (i j : Nat) :
    let u := joined i j
    let q := Depth.map u
    ∀n,rank u≤n → live bob (loadXY u) n → ∀m v,
      ¬parse q.runner m (q.sample (enable u) (pin u) n) n v=true := by
  intro u q n h l m v
  have t : contact u<q.visit (rank u) := (date i j).2.2
  have a : enable u+28≤contact u := (enableDate i j).2.1
  have y : q.visit (rank u)≤q.visit n := by
    rcases Nat.eq_or_lt_of_le h with b|b
    · rw [b];exact Nat.le_refl _
    exact Nat.le_of_lt (q.rising n _ l b)
  have z := q.changed (enable u) (pin u) n (by omega)
  rw [pin,Int.add_sub_cancel,←q.active] at z
  exact reject (Binary.reaches (c:=q.runner) rfl l).2.1 z h

private theorem aligned {x y : Row} {s t : Nat} {z : Int}
    (h : Rightmost (frame x s) y z) (l : s≤t) (r : Int) (g : z≤r) :
    Flare.Copy.flip (run x t) (z+↑t) (r+↑t)=frame y (t-s) r := by
  have h' := Ruler.front h (t-s)
  rw [←Ruler.add,Nat.add_sub_of_le l] at h'
  rw [Flare.Copy.flip]
  by_cases e : z=r
  · subst r
    rw [if_pos rfl]
    have a := h'.1
    unfold frame at *
    cases b : run x t (z+↑t) <;> cases c : run y (t-s) (z+↑(t-s:Nat)) <;> simp_all
  rw [if_neg (by omega)]
  exact h'.2 _ (by omega)

theorem normalized (i j : Nat) :
    let u := joined i j
    let q := Depth.map u
    let start := q.visit (command u)
    skipped u<start ∧ start<enable u ∧
    ∀r≥tap u,edited u (r+↑(enable u))=
      frame (q.runner.row (shorter u)) (enable u-start) r := by
  intro u q start
  have l : start<Depth.enters u := (date i j).1
  have t : Depth.enters u<enable u := (enableDate i j).1
  have a : skipped u<start := by
    change Depth.pace u*shorter u<Depth.pace u*Binary.elapsed bob (loadXY u) (command u)
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h : 2^rank u≤Binary.elapsed bob (loadXY u) (command u) := reserve i j
    have p := Nat.two_pow_pos (rank u)
    unfold shorter
    omega
  obtain ⟨_,_,_,_,_,h⟩ := alternative i j
  exact ⟨a,by omega,aligned (x:=q.board) (s:=start) (t:=enable u) h (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
