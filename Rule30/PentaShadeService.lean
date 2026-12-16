import Rule30.PentaShadeUniversal

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

open DoubleRelay.Bobbin.Track.Retry.Sparse (largest)
open Veil (cursor origin)

def pick (t : Nat) :=
  decide ((base (origin t)+Veil.readAt t)/2^(rank (cursor t))%2=1)

def channel (q : Panel) (x : Row) (a t : Nat) :=
  sample q x a (cursor t) (pick t)

theorem used (q : Panel) (z : Word) (a : Nat) (h : line p w k≠[]) :
    let t := walk p q (row q w z) (w.length+k)
    pick t = select p q w z k ∧
    channel q (row q w z) a t=(line p w k).head?.getD false := by
  have r := route p q w z k h
  dsimp only
  rw [arrive p q w z k h]
  have e : pick (clock p q w z k)=select p q w z k := by
    rw [pick,r.2.1,r.2.2.1]
    rfl
  rw [channel,e,r.2.1,reads q z a h]
  exact ⟨rfl,rfl⟩

variable (p : Two.CM.Table) (s : Two.CM.State) (q : Panel) (z : Word)

local notation "W" => Pulse.input p s
local notation "X" => row q W z
local notation "A" => largest Pulse.source

theorem service (j : Nat) :
    let t := visit q X ((W).length+Pulse.tick j)
    channel q X A t=true ↔ (line Pulse.source W (Pulse.tick j)).head?=some true := by
  dsimp only [visit]
  rw [(used q z A (Pulse.live p s (Pulse.tick j))).2]
  cases (line Pulse.source W (Pulse.tick j)).head? with
  | none => simp
  | some b => simp

/-- Any cofinal set of allowed report numbers works. All warm-up
visits and earlier writes still run, even at skipped dates. -/
theorem retries (allowed : Nat → Prop) (freq : ∀i,∃j,i≤j ∧ allowed j) (cut : Nat) :
    (∃j,cut≤j ∧ allowed j ∧
      channel q X A (visit q X ((W).length+Pulse.tick j))=true) ↔ Two.CM.Terminates p s := by
  rw [←Pulse.retry p s allowed freq cut]
  refine exists_congr fun j => ?_
  exact and_congr_right fun _ => and_congr_right fun _ => service p s q z j

theorem earlier (j : Nat) (h : (W).length≤j) :
    instant Pulse.source q W z (Pulse.tick j) < date A (Pulse.tick j) false :=
  before q z (Pulse.live p s (Pulse.tick j)) (Nat.le_trans h (Pulse.tick_bound j)) (Nat.le_refl _)

theorem freely (g : Fin n → Bool) :
    ∀i:Fin n,
      let u := pad (branch Pulse.source q W g)
      select Pulse.source q W u ((W).length+i.val)=g i ∧
        ∀a,sample q (row q W u) a ((W).length+i.val) (g i)=
          voltage Pulse.source W ((W).length+i.val) :=
  scramble q (fun _ => Pulse.live p s _) g

end Rule30.Penta.Shade
