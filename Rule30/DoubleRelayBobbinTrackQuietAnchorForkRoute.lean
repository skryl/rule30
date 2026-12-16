import Rule30.DoubleRelayBobbinTrackQuietAnchorForkCommands

/-! One cut at the opening reverses both the stationary alarm
and the next active command. At every intermediate tick after
launch the two answers can instead be controlled independently. -/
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


def edit (n : Nat) (early : Bool) (u : Word) (t : Nat) (a b : Bool) :=
  hit (hit (run (initial n early u) t) (release n t) a) (east n early u t) b

def carriedBy (n : Nat) (w : Word) (x y early : Bool) (t : Nat) (z : Row) (v : Bool) :=
  let q := Bisect.held n w x y
  let u := input n w x y
  let r := nextAt n w x y
  let s := sendAt n w x y
  let b := run z (s-t) (east n early u s)
  run z (r-t) (lane n early u r)=false ∧ b=v ∧
    (advance Four.source (Bisect.k n+1) q b).extent=q.extent+(if v then 32 else 0)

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

theorem route {t : Nat} {b : Bool} {z : Row} (a : t≤T)
    (e : z (east n early W t)=(run Z t (east n early W t) ^^ b))
    (h : ∀i>east n early W t,z i=run Z t i) :
    carriedBy n w x y early t z (D ^^ b) := by
  obtain ⟨r,s,p,q⟩ := resumed l x y early
  have g : lane n early W R>east n early W t+↑(R-t) := by
    have f : clock.tap (K+2)<clock.tap (K+1) := clock.decrease (K+1)
    unfold lane offset Station.cutAt east
    omega
  have j := (carry e h (R-t)).2 _ g
  rw [←run_add,Nat.add_sub_of_le (by omega : t≤R),p] at j
  have k := (carry e h (S-t)).1
  rw [←run_add,Nat.add_sub_of_le (by omega : t≤S),
    show east n early W t+↑(S-t)=east n early W S by unfold east;omega,q] at k
  exact ⟨j,k,by rw [k];cases D ^^ b <;> simp [advance,Bisect.payload]⟩

theorem one (a : Bool) :
    let z := hit (run Z M) (east n early W M) a
    Report z (deadline n-M) ((!D) ^^ a) ∧
      carriedBy n w x y early M z (D ^^ a) := by
  dsimp only
  have e := (origin_test M L V a).1
  rw [timing l x y early,at_opening l] at e
  refine ⟨e,route l x y early ?_ (at_site _ _ _) ?_⟩
  · obtain ⟨_,p,t,_⟩ := schedule l x y early
    omega
  intro i g
  rw [hit,if_neg (Int.ne_of_gt g)]

theorem two {t : Nat} (a b : Bool) (u : M<t) (v : t≤T) :
    let z := edit n early W t a b
    Report z (deadline n-t) ((!D) ^^ a) ∧
      carriedBy n w x y early t z (D ^^ b) := by
  dsimp only
  have s := (schedule l x y early).2.2.2
  have h : t-M≤L := by omega
  have g := crossing l x y early (Nat.le_of_lt u) (by omega : t≤T+1)
  have m : right M L (t-M)=east n early W t := by rw [right,east];omega
  have r : release n t<east n early W t := by rw [←g,left,east];omega
  have e := (independent (n:=M) (x:=V) a b (show 0<t-M by omega) h).1
  rw [trial_shape,g,m,Nat.add_sub_of_le (Nat.le_of_lt u),timing l x y early,at_opening l] at e
  refine ⟨e,route l x y early v ?_ ?_⟩
  · rw [edit,at_site,hit,if_neg (Int.ne_of_gt r)]
  intro j z
  rw [edit,hit,if_neg (Int.ne_of_gt z),hit,if_neg (by omega)]

theorem outcomes (p q : Bool) :
    ∃a b,let z := edit n early W T a b
         Report z (deadline n-T) p ∧ carriedBy n w x y early T z q := by
  obtain ⟨_,f,g,_⟩ := schedule l x y early
  refine ⟨(!D) ^^ p,D ^^ q,?_⟩
  have r := two l x y early ((!D) ^^ p) (D ^^ q) (by omega : M<T) (Nat.le_refl T)
  have u : ∀k t : Bool,(k ^^ (k ^^ t))=t := by decide
  simpa only [u] using r

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
