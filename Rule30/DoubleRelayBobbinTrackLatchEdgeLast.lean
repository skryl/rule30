import Rule30.DoubleRelayBobbinTrackLatchEdgeDefs

/-! The bit at distance 2^h from the right edge becomes the last
bit precisely when the false-phase halving steps switch to true.
Propagate this local certificate through every live macro step. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false

variable {α : Type} {c : Controller α} {P : Word} {R : List α → Word → Prop}
  {w : List α} {v : Word}

def SafeStep (c : Controller α) (P : Word) (R : List α → Word → Prop) : Prop :=
  ∀ w t, Ready c w → R w t → kind c w≠.halt →
    ∃h,t.length%2^(h+2)=2^h ∧ t[t.length-2^h]?=some true ∧
      R (Track.step c w) ([false] ++ Select (P++[false]) t h)

theorem marker {h t n : Nat} (len : v.length=2^h*(4*t+1))
    (b : v[v.length-2^h]?=some true) (l : n<h+2)
    (hit : ((machine P).state (false,v) n).1=true) :
    n=h+1 ∧ ((machine P).state (false,v) n).2.getLast?=some true := by
  induction h generalizing n v with
  | zero =>
    have k : n=1 := by
      have : n≠0 := fun e => by rw [e] at hit; contradiction
      omega
    subst n
    simp only [Nat.pow_zero,Nat.one_mul] at len b
    refine ⟨rfl,?_⟩
    rw [Machine.state,Machine.state,halve]
    change (thin v).getLast?=some true
    rw [List.getLast?_eq_getElem?,thin_at,thin_length,
      show 2*((v.length+1)/2-1)=v.length-1 by omega]
    exact b
  | succ h ih =>
    have m : n≠0 := fun e => by rw [e] at hit; contradiction
    rw [Nat.pow_succ,Nat.mul_right_comm] at len
    rw [Nat.pow_succ] at b
    have r : (machine P).state (false,v) n=(machine P).state (false,thin v) (n-1) := by
      rw [←Nat.add_sub_of_le (by omega : 1≤n),Machine.advance,Machine.state,Machine.state,
        halve,decide_eq_false (show ¬v.length%2=1 by omega)]
      rw [Nat.add_sub_of_le (by omega : 1≤n)]
    rw [r] at hit ⊢
    have f : (thin v).length=2^h*(4*t+1) := by rw [thin_length];omega
    have g : (thin v)[(thin v).length-2^h]?=some true := by
      rw [thin_at,thin_length,show 2*((v.length+1)/2-2^h)=v.length-2^h*2 by omega]
      exact b
    obtain ⟨a,z⟩ := ih f g (by omega : n-1<h+2) hit
    exact ⟨by omega,z⟩

theorem safeLast (p : SafeStep c P R)
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (rel : R w v) (no : ¬ Halts (Track.step c) (·=[]) w) : Last P v := by
  intro n
  induction n using Nat.strongRecOn generalizing w v with
  | ind n ih =>
    have active : w≠[] := fun e => no ⟨0,e⟩
    have live : kind c w≠.halt :=
      fun e => no ⟨1,by rw [iterateSource,iterateSource,Track.step,e]⟩
    obtain ⟨h,d,b,g⟩ := p w v (safe 0 active) rel live
    by_cases a : n<h+2
    · let t := v.length/2^(h+2)
      have len : v.length=2^h*(4*t+1) := by
        rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←d]
        exact (Nat.div_add_mod _ _).symm
      exact fun hit => (marker len b a hit).2
    have r := ih (n-(h+2)) (by omega) (fun i => safe (i+1)) g
      (fun ⟨i,z⟩ => no ⟨i+1,z⟩)
    rw [←selected P v h d,←Machine.advance,Nat.add_sub_of_le (by omega)] at r
    exact r

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
