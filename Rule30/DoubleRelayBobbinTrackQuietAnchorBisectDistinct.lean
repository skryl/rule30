import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectVeto

/-! The generated opening still distinguishes every packet.
The later calibrated pulse and capture have width-only dates. -/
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
open Square (Cell strip cells)

private theorem unletter {u v : Word} (e : Weave.input u=Weave.input v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [Weave.input,Weave.letter] at e
  | cons x u ih =>
    cases v with
    | nil => cases x <;> simp [Weave.input,Weave.letter] at e
    | cons y v =>
      cases x <;> cases y <;> simp [Weave.input,Weave.letter] at e <;> rw [ih e]

private theorem bits {u v : List Cell} (e : strip u=strip v) :
    u.map Cell.bit=v.map Cell.bit := by
  induction u generalizing v with
  | nil => cases v <;> simp [strip,Square.block] at *
  | cons x u ih =>
    cases v with
    | nil => simp [strip,Square.block] at e
    | cons y v =>
      have g : x.bit=y.bit ∧ strip u=strip v := by
        simp [strip,Square.block] at e
        exact ⟨e.1,e.2.2.2.2.2⟩
      rw [List.map_cons,List.map_cons,g.1,ih g.2]

private theorem apart {u v : Word} {x y : Bool} {j : Nat} (l : u.length=v.length)
    (h : Axis.put x j u=Axis.put y j v) : x=y ∧ u=v := by
  induction j generalizing u v with
  | zero => exact List.cons.inj h
  | succ j ih =>
    cases u with
    | nil => cases v <;> simp [Axis.put] at * <;> exact h
    | cons a u =>
      cases v with
      | nil => simp at l
      | cons b v =>
        rw [Axis.put,Axis.put,List.cons.injEq] at h
        rw [List.length_cons,List.length_cons] at l
        obtain ⟨p,q⟩ := ih (Nat.succ.inj l) h.2
        rw [h.1,q,p]
        exact ⟨rfl,rfl⟩

private theorem addOne (w : Word) (b : Bool) (j : Nat) :
    (Axis.put b j w).length=w.length+1 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => cases w <;> simp [Axis.put,ih]


theorem distinguish {g : Gate} {w v : Word} {x y b c : Bool}
    (l : w.length=v.length) (e : packet g w x y=packet g v b c) : w=v ∧ x=b ∧ y=c := by
  have q := bits (u:=cells g w x y) (v:=cells g v b c) (unletter e)
  rw [Square.literal,Square.literal,vector,vector] at q
  have t : (Axis.put y g.k w).length=(Axis.put c g.k v).length := by rw [addOne,addOne,l]
  obtain ⟨m,u⟩ := apart t q
  obtain ⟨j,z⟩ := apart l u
  exact ⟨z,m,j⟩

variable {n : Nat} {w : Word} (l : w∈packets n) (x y : Bool)
local notation "K" => k n
local notation "T" => tick n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => result n x y
local notation "U" => opening n w x y
local notation "P" => trigger n
include l

theorem widthAt : (List.length W)=56*(n+2) := by
  rw [input,packet,Weave.length,Square.size,label l]
  omega

theorem specific {v : Word} (u : v∈packets n) {b c : Bool} (e : U=opening n v b c) :
    w=v ∧ x=b ∧ y=c := by
  have m := (widthAt l x y).trans (widthAt u b c).symm
  have p : Station.atTick source W 1 1=Station.atTick source (input n v b c) 1 1 := by
    rw [Station.atTick,Station.atTick,rank l,rank u]
    exact congrArg (·+2^(K+2)) e
  exact distinguish ((label l).trans (label u).symm)
    (g:=settings n) (Station.unique (by decide) (by decide) m p)

theorem recover {v : Word} (u : v∈packets n) {b c : Bool} (e : Z=installed n v b c) :
    w=v ∧ x=b ∧ y=c := by
  have q : Station.view W K T=Station.view (input n v b c) K T :=
    funext (fun i => congrFun e (i+Station.shiftBy K T))
  have m := (widthAt l x y).trans (widthAt u b c).symm
  apply specific l x y u
  rw [opening,opening,←(Station.preserved W K T source (j:=1) (Nat.le_of_eq (rank l x y)) 1).2.1,
    ←(Station.preserved (input n v b c) K T source (j:=1) (Nat.le_of_eq (rank u b c)) 1).2.1,
    q,m]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
