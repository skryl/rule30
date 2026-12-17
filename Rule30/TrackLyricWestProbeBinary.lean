import Rule30.TrackLyricWestProbeSync

/-! The leading two one-bits of a physical diagonal depth give the
status by their separation modulo three. Neither the panel period
nor a decoded symbol enters the binary test. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (high exponent dyadic rawData)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1500

def lead (H : Nat) := 2^H.log2
def tail (H : Nat) := H-lead H
def distance (H : Nat) := H.log2-(tail H).log2
def positiveBit (H : Nat) := decide (distance H%3=0)

variable {p : CTS.Program} {w : Word} {H E L j n k h r t : Nat}

theorem logarithm (x : Nat) (l : 2^j≤x) (u : x<2*2^j) : x.log2=j := by
  have := Nat.two_pow_pos j
  have z : x≠0 := by omega
  have d := (Nat.le_log2 z).mpr l
  have a := (Nat.log2_lt z).mpr (show x<2^(j+1) by rw [Nat.pow_succ];omega)
  omega

theorem position (h : Nat) (d : 0<j) (l : 2^j<2*h) (u : h<2*2^j) :
    h.log2=if 2^j≤h then j else j-1 := by
  split
  next e => exact logarithm h e u
  next e =>
    have a : 2^j=2*2^(j-1) := by rw [←Nat.pow_succ',show Nat.succ (j-1)=j by omega]
    exact logarithm h (by omega) (by omega)

theorem separation (b : n+1≤E) (a : 1<2^L) (m : 8^n<2*h) (u : h<2*8^n)
    (e : H=2^L*(8^E+h)+1) :
    H.log2=L+3*E ∧ tail H=2^L*h+1 ∧
      distance H=3*(E-n)+(if 8^n≤h then 0 else 1) := by
  have d : 2^(L+3*E)=2^L*8^E := by rw [Nat.pow_add,Nat.pow_mul]
  have c : 2^(L+3*n)=2^L*8^n := by rw [Nat.pow_add,Nat.pow_mul]
  let r := 2^L*h+1
  have ra : 2^(L+3*n)<2*r := by
    have g := Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos L)
    rw [Nat.mul_left_comm _ 2] at g
    unfold r
    omega
  have rb : r<2*2^(L+3*n) := (Stretch.above a u).1
  have rc : r<2^(L+3*E) := Nat.lt_of_lt_of_le rb (by
    rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mul_add] at e
  have g : H.log2=L+3*E := by apply logarithm <;> unfold r at rc <;> omega
  have y : tail H=r := by rw [tail,lead,g,d];unfold r;omega
  refine ⟨g,y,?_⟩
  have z : 0<L := by cases L with
    | zero => contradiction
    | succ _ => omega
  have s : 2^(L+3*n)≤r ↔ 8^n≤h := by
    unfold r
    constructor
    · intro l
      apply Classical.byContradiction
      intro bad
      have := Nat.mul_le_mul_left (2^L) (show h+1≤8^n by omega)
      rw [Nat.mul_succ] at this
      omega
    intro l
    have := Nat.mul_le_mul_left (2^L) l
    omega
  rw [distance,g,y,position r (by omega) ra rb]
  simp only [s]
  split <;> omega

theorem coordinate (p : CTS.Program) (w : Word) (k : Nat) (i : 0<k)
    (a : large p w k)
    (e : H=2^exponent p*(block p w.length k+(Queue.body w+1+scale k (line p w k)))+1) :
    H.log2=exponent p+3*level p w.length k ∧
    tail H=2^exponent p*(Queue.body w+1+scale k (line p w k))+1 ∧
    (positiveBit H=true ↔ line p w k=[]) := by
  have y : 8^(Empty.tailAt p w k)<2*(Queue.body w+1+scale k (line p w k)) := by
    have g : 8^(Empty.tailAt p w k)<2*scale k (line p w k) := West.range ..
    omega
  obtain ⟨g,b,c⟩ := separation (size i p w) (dyadic p).2 y (Stretch.band a).1 e
  refine ⟨g,b,?_⟩
  rw [positiveBit,decide_eq_true_eq,c]
  simp only [(Stretch.band a).2]
  by_cases q : line p w k=[] <;> simp [q] <;> omega

end Rule30.TrackLyric.West.Probe.Sync
