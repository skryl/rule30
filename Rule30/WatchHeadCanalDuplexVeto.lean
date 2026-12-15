import Rule30.WatchHeadCanalDuplexEssential

/-! The marked head itself remains necessary on every valid row,
in addition to every subsequent redundant equality check. -/
namespace Rule30.SparseTag.Tide.Duplex
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (B : Nat) (xs : Bits) (n : Nat) (b : Bool)

variable (a : size xs.length n≤B)
include a

theorem free {x : Row} (h : Cable.Ferry.Below x (sample B xs n b) (point B xs n)) :
    (Prefix.alarm.eventually x ↔ x (point B xs n)=true) ∧
    ((∃t,lost x t) ↔ x (point B xs n)=true) ∧
    (x (point B xs n)=false → Silent x (time xs n)) := by
  have l := fits B xs n xs xs
  have p := Cable.Duplex.pass (x:=x) l
    (fun i e => (h i e).trans (waiting B xs n b a i e))
  rw [←point,tests,Cable.Duplex.matched,Bool.and_true] at p
  have r := Cable.Duplex.timeline l
  rw [tests] at r
  obtain ⟨u,v⟩ := Cable.Latch.reportsPass p (by omega)
  refine ⟨u,v,?_⟩
  intro g
  rw [g] at p
  rw [←moment B xs n a]
  exact p.silent r

theorem intervention :
    let q := clock B xs n b
    let x := Fork.cut q (address xs.length n+1) (time xs n)
    (Prefix.alarm.eventually x ↔ b=false) ∧ ((∃t,lost x t) ↔ b=false) ∧
    (b=true → Silent x (time xs n)) := by
  dsimp only
  rw [Fork.cut,location B xs n b a,actual]
  let z := flipCell (sample B xs n b) (point B xs n)
  have p := free B xs n b a (x:=z) (fun i l => by
    rw [show z=flipCell _ _ from rfl,flipCell,trial,if_neg (by omega)])
  have f : z (point B xs n)=(!b) := by
    unfold z
    rw [flipCell,trial,if_pos rfl,contact B xs n b a]
  rw [f,Bool.not_eq_true',Bool.not_eq_false'] at p
  exact p

omit a in
theorem erased :
    let q := clock B xs n true
    ¬q.Mark program.size 3 (Fork.viewed q (address xs.length n+1) (time xs n) 0) :=
  Fork.noMark (c:=clock B xs n true) (n:=age xs n) (j:=address xs.length n)
    (v:=[false,false,false]++stream (Depth.arm ((3*Ratio.half n+1)/2) false++
      Depth.group ((Ratio.half n+1)/2))) (positiveRank B xs n)
    (Fork.contrast (t:=time xs n) (d:=0) (m:=age xs n) rfl) _ _

end Rule30.SparseTag.Tide.Duplex
