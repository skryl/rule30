import Rule30.DoubleRelayBobbinTrackQuietAnchorForkMount

/-! The same installed row realizes every earlier command,
the generated pulse, its width-only repeat and the two
resumed commands. No new row is installed between any of them. -/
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


def lane (n : Nat) (early : Bool) (u : Word) (t : Nat) :=
  clock.tap (Bisect.k n+1)+↑t+offset n early u

theorem clocked (n : Nat) (early : Bool) (u : Word) {i : Nat} (g : i≤Bisect.k n+2) :
    hands Four.source u.length (window n early u) i=hands Four.source u.length (board u) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hands,hands,ih (by omega)]
    apply congrArg (advance _ _ _)
    apply Ruler.same (above n early u)
    rcases show i=Bisect.k n+1 ∨ i<Bisect.k n+1 by omega with rfl|l
    · exact Int.le_refl _
    exact Int.le_of_lt (clock.decreasing (by omega))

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

theorem before {i : Nat} (g : i<K) :
    let t := Anchor.command Four.source (List.length W) (window n early W) i 0
    t<U ∧ run Z t (clock.tap (i+1)+↑t+offset n early W)=
      (HiddenTile.Ivy.Fifo.line Four.source W i).headD false := by
  have p : i<visit Four.source (List.length W) (board W) 1 := by
    rw [show visit Four.source (List.length W) (board W) 1=K from Bisect.rank l x y]
    exact g
  have a := (inside Four.source W 0 i (Nat.lt_succ_self 0) (Nat.zero_le _) p).2
  dsimp only
  rw [Anchor.command,clocked n early W (by omega : i≤K+2)]
  refine ⟨a,?_⟩
  rw [follows n early W _ (Int.le_of_lt (clock.decreasing (by omega : i+1<K+2)))]
  exact (Anchor.reads _ _ _ _).trans (exact_bits _ _ _)

theorem raw : run Z U (east n early W U)= !D ∧
    run Z P (east n early W P)= !D ∧ run Z T (east n early W T)=D := by
  rw [axis,axis,axis]
  have h := Bisect.original l x y
  rw [Bisect.onRay,Bisect.onRay] at h
  exact ⟨h.1,h.2.1,Bisect.capture l x y⟩

theorem emitted (r : Nat) :
    run Z (P+Bisect.delay n r) (east n early W (P+Bisect.delay n r))= !D ∧
    run Z (T+Bisect.delay n r) (east n early W (T+Bisect.delay n r))=D := by
  have e := Bisect.emitted l x y r
  rw [Bisect.onRay,Bisect.onRay] at e
  rw [axis,axis]
  exact e

theorem resumed :
    T<R ∧ R<S ∧ run Z R (lane n early W R)=false ∧ run Z S (east n early W S)=D := by
  have g := Bisect.interval l x y
  obtain ⟨r,s⟩ := Bisect.resumed l x y
  refine ⟨g.2.1,g.2.2.1,?_,?_⟩
  · rw [lane,follows n early W _ (Int.le_of_lt (clock.decrease (K+1))),r]
    exact (Anchor.reads _ _ _ _).trans (Bisect.flags l x y).1
  rw [axis,s]
  exact (Anchor.reads _ _ _ _).trans (Bisect.flags l x y).2

theorem synchronized {t : Nat} (a : P≤t) (b : t≤T+1) :
    run Z t (release n t)= !D :=
  carried l x y early (Nat.le_trans (schedule l x y early).2.1 a) b

theorem coordinates :
    release n M=east n early W M ∧ release n T<east n early W T ∧
    run Z T (release n T)= !D ∧ run Z T (east n early W T)=D := by
  obtain ⟨_,p,t,v⟩ := schedule l x y early
  refine ⟨?_,?_,synchronized l x y early (Nat.le_of_lt t) (by omega),(raw l x y early).2.2⟩
  · rw [←crossing l x y early (Nat.le_refl _) (by omega),left,Nat.sub_self,
      Int.natCast_zero,Int.sub_zero]
    rfl
  rw [←crossing l x y early (by omega : M≤T) (by omega),left,east]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
