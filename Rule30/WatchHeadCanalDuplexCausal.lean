import Rule30.WatchHeadCanalDuplexMark

/-! Interventions on the true generated head. Changing only its
moving cell vetoes every report, even with all later checks intact.
On the live decoy side a high can be defeated by a later check. -/
namespace Rule30.SparseTag.Tide.Duplex.Challenge
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
open Cable.Duplex (valid)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

def atTrial (i : Nat) := run (physical B xs n b) (time xs n+9*i)
def above := run (inlet B xs n b).feed (u B xs n)
def edited (i : Nat) (j : Bool) :=
  flipCell (atTrial B xs n b i) (operand B xs n i j)

variable (a : size xs.length n≤B)
include a

theorem atLaunch : sample B xs n b=
    Cable.Duplex.launch (K B) (u B xs n) (trials B xs n b) (above B xs n b) := by
  rw [sample,←moment B xs n a]
  exact (Cable.Duplex.installed _ _ _ (inlet B xs n b).feed).1

theorem held : above B xs n b (point B xs n)=(b || mode xs) := by
  have g := contact B xs n b a
  rw [atLaunch B xs n b a,Cable.Duplex.launch,Cable.Duplex.board,
    Cable.Duplex.join,if_neg (by unfold point;omega)] at g
  exact g

theorem free {x : Row} (h : Cable.Ferry.Below x (sample B xs n b) (point B xs n)) :
    let v := x (point B xs n) && (b || !mode xs)
    (Prefix.alarm.eventually x ↔ v=true) ∧ ((∃t,lost x t) ↔ v=true) ∧
    (v=false → Silent x (time xs n)) := by
  have l := timed B xs n b
  have p := Cable.Duplex.pass (x:=x) l
    (fun i e => (h i e).trans (waiting B xs n b a i e))
  rw [←point,checks B xs n b a] at p
  have r := Cable.Duplex.timeline l
  obtain ⟨u,v⟩ := Cable.Latch.reportsPass p (by omega)
  refine ⟨u,v,?_⟩
  intro g
  rw [g] at p
  rw [←moment B xs n a]
  exact p.silent r

theorem intervention :
    let q := clock B xs n b
    let x := Fork.cut q (address xs.length n+1) (time xs n)
    (Prefix.alarm.eventually x ↔ b=false ∧ mode xs=false) ∧
    ((∃t,lost x t) ↔ b=false ∧ mode xs=false) ∧
    (b=true ∨ mode xs=true → Silent x (time xs n)) := by
  dsimp only
  rw [Fork.cut,location B xs n b a,actual]
  let z := flipCell (sample B xs n b) (point B xs n)
  have p := free B xs n b a (x:=z) (fun i l => by
    rw [show z=flipCell _ _ from rfl,flipCell,trial,if_neg (by omega)])
  have f : z (point B xs n)=(!(b || mode xs)) := by
    unfold z
    rw [flipCell,trial,if_pos rfl,contact B xs n b a]
  dsimp only at p
  rw [f,show (!(b || mode xs) && (b || !mode xs))=(!(b || mode xs)) by
    cases b <;> cases mode xs <;> rfl,Bool.not_eq_true',Bool.not_eq_false',
    Bool.or_eq_false_iff,Bool.or_eq_true] at p
  exact p

omit a in
theorem erased :
    let q := clock B xs n true
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock B xs n true) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank B xs n)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

end Rule30.SparseTag.Tide.Duplex.Challenge
