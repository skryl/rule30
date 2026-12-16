import Rule30.DoubleRelayBobbinTrackQuietAnchorForkSplit

/-! Two launch options. Take the generated opening directly, or
its width-only repeat. Either way all inputs share a deadline,
a final loader and a western calendar from the repeat onwards. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open TrackBeacon (clock)
open Bisect (packets opening trigger input nextAt sendAt held)

def plan (n : Nat) (early : Bool) (u : Word) :=
  if early then date Four.source u.length (board u) 1 1 else trigger n
def delay (n : Nat) (early : Bool) (u : Word) := Bisect.tick n+1-plan n early u
def datum (n : Nat) (u : Word) := Station.data u (Bisect.k n)
def mount (n : Nat) (early : Bool) := code (plan n early) (delay n early) (datum n)
def initial (n : Nat) (early : Bool) (u : Word) :=
  row (plan n early u) (delay n early u) (datum n u)
def east (n : Nat) (early : Bool) (u : Word) (t : Nat) :=
  source (plan n early u) (delay n early u)+↑t
def offset (n : Nat) (early : Bool) (u : Word) :=
  source (plan n early u) (delay n early u)-Station.cutAt (Bisect.k n)
def window (n : Nat) (early : Bool) (u : Word) : Row :=
  fun i => initial n early u (i+offset n early u)
def release (n : Nat) (t : Nat) : Int := tip (Bisect.tick n+1+560) (Bisect.tick n+1-t)
def deadline (n : Nat) := due 0 (Bisect.tick n+1)

theorem above (n : Nat) (early : Bool) (u : Word) :
    ∀i≥Station.cutAt (Bisect.k n),window n early u i=board u i := by
  let c := Station.cutAt (Bisect.k n)
  intro i l
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=c+↑j := ⟨(i-c).toNat,by omega⟩
  rw [window,offset,show c+↑j+(source (plan n early u) (delay n early u)-c)=
    source (plan n early u) (delay n early u)+↑j+↑(0:Nat) by omega]
  exact (upper _ _ _ 0 j).trans (Station.decode _ _ _)

theorem follows (n : Nat) (early : Bool) (u : Word) {i : Int} (t : Nat)
    (l : Station.cutAt (Bisect.k n)≤i) :
    run (initial n early u) t (i+↑t+offset n early u)=run (board u) t (i+↑t) := by
  have e (s : Nat) (j : Int) : run (window n early u) s j=
      run (initial n early u) s (j+offset n early u) := by
    induction s generalizing j with
    | zero => rfl
    | succ s ih => rw [run,run,Rule30.step,Rule30.step,ih,ih,ih];congr 2 <;> omega
  rw [←e]
  exact Ruler.same (above n early u) t i l

theorem axis (n : Nat) (early : Bool) (u : Word) (t : Nat) :
    run (initial n early u) t (east n early u t)=ray (board u) (Bisect.k n+1) t := by
  rw [east,show source (plan n early u) (delay n early u)+↑t=
    Station.cutAt (Bisect.k n)+↑t+offset n early u by unfold offset;omega]
  exact follows n early u t (Int.le_refl _)

theorem tracked (n : Nat) (u : Word) (t : Nat) :
    (walk (datum n u) t).testBit 0=ray (board u) (Bisect.k n+1) t := by
  have e := upper (plan n true u) (delay n true u) (datum n u) t 0
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.symm.trans (axis n true u t)

variable {n : Nat} {w : Word} (l : w∈packets n) (x y early : Bool)
local notation "K" => Bisect.k n
local notation "T" => Bisect.tick n
local notation "W" => input n w x y
local notation "M" => plan n early W
local notation "L" => delay n early W
local notation "V" => datum n W
local notation "Z" => initial n early W
local notation "D" => Bisect.result n x y
local notation "U" => opening n w x y
local notation "P" => trigger n
local notation "R" => nextAt n w x y
local notation "S" => sendAt n w x y
include l

theorem schedule : U≤M ∧ M≤P ∧ P<T ∧ M+L=T+1 := by
  obtain ⟨u,p,_⟩ := Bisect.prior l x y
  rw [delay,show M=(if early then U else P) from rfl]
  split <;> omega

theorem prepared : (mount n early).row W=Z := by
  apply encoded
  have v := (schedule l x y early).2.2.2
  have a := Bisect.odd l
  omega

theorem timing : due M L=deadline n := by
  have v := (schedule l x y early).2.2.2
  unfold deadline due waitFor budget
  simp only [v,Nat.zero_add]
  omega

theorem crossing {t : Nat} (a : M≤t) (b : t≤T+1) :
    left M L (t-M)=release n t := by
  have v := (schedule l x y early).2.2.2
  rw [left_tip M (by omega : t-M≤L),release,budget,v,
    show L-(t-M)=T+1-t by omega]

theorem at_opening : (walk V M).testBit 0= !D := by
  rw [tracked,←Bisect.onRay x y]
  obtain ⟨u,p,_⟩ := Bisect.original l x y
  cases early
  · exact p
  exact u

theorem delivered : Report Z (deadline n) (!D) := by
  rw [←timing l x y early,←at_opening l x y early]
  exact report _ _ _

theorem correct : Watched.alarm.eventually ((mount n early).row W) ↔
    Halts CTS.next CTS.halted (CTS.initial Four.source W) := by
  rw [prepared l,initial,forward,at_opening l]
  have e : Halts CTS.next CTS.halted (CTS.initial Four.source W) ↔ D=false :=
    Square.terminal _ _ _ _
  rw [e]
  cases D <;> decide

theorem carried {t : Nat} (a : M≤t) (b : t≤T+1) : run Z t (release n t)= !D := by
  have v := (schedule l x y early).2.2.2
  have g := west_bit M V (show t-M≤L by omega)
  rw [Nat.add_sub_of_le a,crossing l x y early a b,at_opening l] at g
  exact g

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
