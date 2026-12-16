import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectPulse

/-! Isolate the original marker, width-only pulse and capture.
An edit at either of the first two sites reverses every later
sample on that ray. A compensating edit restores the upper half. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false

def turnAt (n : Nat) (z : Row) (t : Nat) : Row :=
  fun i => if i=pos n t then !run z t i else run z t i

def repair (n : Nat) (z : Row) (u t : Nat) : Row :=
  fun i =>
    let y := run (turnAt n z u) (t-u)
    if i=pos n t then !y i else y i

theorem fringe (n : Nat) (z : Row) {u t : Nat} (h : u≤t) :
    Rightmost (run (turnAt n z u) (t-u)) (run z t) (pos n t) := by
  have e : Rightmost (turnAt n z u) (run z u) (pos n u) := by
    refine ⟨by simp [turnAt],fun i h => ?_⟩
    simp [turnAt,Int.ne_of_gt h]
  have r := e.after (t-u)
  rw [←run_add,Nat.add_sub_of_le h,show pos n u+↑(t-u)=pos n t by unfold pos;omega] at r
  exact r

theorem neutralized (n : Nat) (z : Row) {u t v : Nat} (h : u≤t) (l : t≤v) :
    ∀i≥pos n v,run (repair n z u t) (v-t) i=run z v i := by
  have e := fringe n z h
  have a : ∀i≥pos n t,repair n z u t i=run z t i := by
    intro i g
    rcases show i=pos n t ∨ i>pos n t by omega with rfl|x
    · dsimp only [repair]
      rw [if_pos rfl,Bool.eq_not_of_ne e.1,Bool.not_not]
    dsimp only [repair]
    rw [if_neg (Int.ne_of_gt x)]
    exact e.2 _ x
  intro i g
  have y := Ruler.same a (v-t) (i-↑(v-t)) (by unfold pos at *;omega)
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel,←run_add,Nat.add_sub_of_le l] at y

variable {n : Nat} {w : Word} (l : w∈packets n) (x y : Bool)
local notation "K" => k n
local notation "T" => tick n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => result n x y
local notation "U" => opening n w x y
local notation "P" => trigger n
include l

theorem propagate :
    run (turnAt n Z U) (P-U) (pos n P)=D ∧
    run (turnAt n Z P) (T-P) (site n)= !D ∧
    (∀i≥site n,run (repair n Z U P) (T-P) i=run Z T i) := by
  obtain ⟨a,b,_⟩ := prior l x y
  have u := Bool.eq_not_of_ne (fringe n Z (Nat.le_of_lt a)).1
  have v := Bool.eq_not_of_ne (fringe n Z (Nat.le_of_lt b)).1
  rw [(original l x y).2.1,Bool.not_not] at u
  have h : run Z T (pos n T)=D := sample l x y
  rw [h] at v
  exact ⟨u,v,neutralized n Z (Nat.le_of_lt a) (Nat.le_of_lt b)⟩

theorem lost {t : Nat} (u : t≤P) (r : Nat) :
    run (turnAt n Z t) (P+delay n r-t) (pos n (P+delay n r))=D ∧
    run (turnAt n Z t) (T+delay n r-t) (pos n (T+delay n r))= !D := by
  have h := (prior l x y).2.1
  have p := Bool.eq_not_of_ne (fringe n Z (show t≤P+delay n r by omega)).1
  have q := Bool.eq_not_of_ne (fringe n Z (show t≤T+delay n r by omega)).1
  rw [(emitted l x y r).1,Bool.not_not] at p
  rw [(emitted l x y r).2] at q
  exact ⟨p,q⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
