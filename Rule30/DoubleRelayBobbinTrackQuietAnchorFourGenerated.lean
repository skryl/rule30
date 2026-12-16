import Rule30.DoubleRelayBobbinTrackQuietAnchorFourStation

/-! All K prerequisite raw reads survive. A change to the generated
mark reverses the later capture and excludes every point farther east.
The intervention at capture itself is a separate test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Station
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false


def pos (n t : Nat) := start (contact n)+(t : Int)
def view (n : Nat) (a b : Bool) := Station.view (input n a b) (span n) (contact n)

variable (n : Nat) (a b : Bool)
local notation "K" => span n
local notation "W" => input n a b
local notation "T" => contact n
local notation "U" => before n a b
local notation "Z" => installed n a b
local notation "D" => verdict n a b

theorem upTo {i : Nat} (h : i<K) :
    let t := Anchor.command source (List.length W) (view n a b) i 0
    t<U ∧ run Z t (clock.tap (i+1)+↑t+Station.shiftBy K T)=
      (line source W i).headD false := by
  have e : i<visit source (List.length W) (board W) 1 := by
    rw [show visit source (List.length W) (board W) 1=K from rank n _ _ _]
    exact h
  have l := (inside source W 0 i (Nat.lt_succ_self 0) (Nat.zero_le _) e).2
  obtain ⟨g,u⟩ := Station.command W K T source (i:=i) (by omega) 0
  rw [exact_bits] at u
  exact ⟨g.symm ▸ l,u⟩

theorem online (loss : Nat → Nat) :
    receiver source (List.length W) (view n a b) loss 1=Anchor.prepared source W 2 ∧
    observe source (List.length W) (view n a b) loss 1=D := by
  have h : Station.horizon source W 1≤K := Nat.le_of_eq (rank n _ _ _)
  refine ⟨Station.received _ _ _ _ loss h,?_⟩
  rw [view,Station.raw _ _ _ _ loss h,input,packet,source,exact_x,steady,verdict]
  exact decide_eq_decide.mpr (none _ _ _)

theorem onRay (t : Nat) : run Z t (pos n t)=ray (board W) (K+1) t := by
  rw [installed,pos,show start T+↑t=Station.cutAt K+↑t+Station.shiftBy K T
    by unfold Station.shiftBy;omega]
  exact Station.retained _ _ _ _ _ (Int.le_refl _)

theorem pulseBefore :
    U<T ∧ run Z U (pos n U)=D ∧ run Z T (site n)= !run Z U (pos n U) := by
  have k : visit source (List.length W) (board W) 1=K := rank n _ _ _
  have e : run Z U (pos n U)=D := by
    rw [onRay,←k]
    change pulse source (List.length W) (board W) 1 1=_
    rw [input,packet,source,exact_x,steady,verdict]
    exact decide_eq_decide.mpr (none _ _ _)
  exact ⟨previous n a b,e,by rw [e,sample]⟩

def turnAt (n : Nat) (x : Row) (t : Nat) : Row :=
  fun i => if i=pos n t then !run x t i else run x t i

theorem fringe {t u : Nat} (g : t≤u) :
    Rightmost (run (turnAt n Z t) (u-t)) (run Z u) (pos n u) := by
  have e : Rightmost (turnAt n Z t) (run Z t) (pos n t) := by
    refine ⟨by simp [turnAt],fun i h => ?_⟩
    simp [turnAt,Int.ne_of_gt h]
  have r := e.after (u-t)
  rw [←run_add,Nat.add_sub_of_le g,show pos n t+↑(u-t)=pos n u by unfold pos;omega] at r
  exact r

theorem intervene :
    run (turnAt n Z U) (T-U) (site n)=D ∧
    ∀i>site n,run (turnAt n Z U) (T-U) i=run Z T i := by
  have e := fringe n a b (Nat.le_of_lt (previous n a b))
  refine ⟨?_,e.2⟩
  have h : run (turnAt n Z U) (T-U) (site n)= !run Z T (site n) := Bool.eq_not_of_ne e.1
  rwa [sample,Bool.not_not] at h

theorem retries (r : Nat) :
    let t := T+2^(K+3)*r
    run Z t (pos n t)= !D ∧ run (turnAt n Z U) (t-U) (pos n t)=D := by
  have l := previous n a b
  have q : run Z T (pos n T)= !D := sample n a b
  rw [onRay] at q
  dsimp only
  have z : run Z (T+2^(K+3)*r) (pos n (T+2^(K+3)*r))= !D :=
    (onRay n a b _).trans ((periodic W (K+1) T r).trans q)
  refine ⟨z,?_⟩
  have g := Bool.eq_not_of_ne (fringe n a b
    (show U≤T+2^(K+3)*r by omega)).1
  rwa [z,Bool.not_not] at g

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
