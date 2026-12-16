import Rule30.CopperGuardAtlasTable

/-!
Every clause of the independent three-state evaluation can be
checked at its actual physical boundary. Both operands of the
final identification are genuine Rule 30 cells. The moving
parse and the scanner have distinct roles.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

variable (f : Word → Bool) (x : Word)

def instant (n : Nat) := (board f x).instant n - date f x 0
def lane (k : Nat) := (board f x).site k - (board f x).shift

theorem registers (u v : List Map) (e : code f x=u++v) :
    let y := run (row f x) (instant f x u.length)
    let k := lane f x v.length
    y (k+4)=primary (compute u 0) ∧ y (k+36)=second (compute u 0) := by
  have h : date f x 0≤(board f x).instant u.length :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (first f x) (ahead f x))) (Nat.le_add_right _ _)
  dsimp only
  rw [instant,after _ _ _ h]
  exact (board f x).intermediate u v e

theorem clauseAt (ys zs : List Word) (e : entries x.length=ys++zs) :
    let y := run (row f x) (instant f x (ys.length*(x.length+1)))
    let k := lane f x (zs.length*(x.length+1))
    y (k+4)=true ↔ x∈ys ∧ f x=true := by
  have u (a : Word) (r : a∈ys) : a.length=x.length := by
    apply (member a _).mp
    rw [e]
    exact List.mem_append_left _ r
  have v (a : Word) (r : a∈zs) : a.length=x.length := by
    apply (member a _).mp
    rw [e]
    exact List.mem_append_right _ r
  have g := (registers f x (ys.flatMap (clause f x)) (zs.flatMap (clause f x))
    (by rw [code,e,List.flatMap_append])).1
  have t := decision f x ys false
  simp only [Bool.false_eq_true,false_or,if_false] at t
  rw [bulk _ _ _ u,bulk _ _ _ v,t] at g
  dsimp only
  rw [g]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by decide) (by assumption)

theorem signal :
    let b := board f x
    let j := index x
    let K := (code f x).length
    let c := clock f x
    let H := b.point (date f x j) b.pin
    let D := b.point b.visit b.pin
    c.tap (j+1)=b.pin ∧
    run (row f x) (time f x j) H=(!f x) ∧
    run (row f x) (instant f x K) (lane f x 0+4)=f x ∧
    run (row f x) (b.visit-date f x 0) D=(!f x) := by
  have g := matched f x
  have e : date f x (index x)=(board f x).tick (bootTape f x) := g.launch
  have v : date f x 0≤(board f x).visit :=
    Nat.le_of_lt (Nat.lt_trans (Nat.lt_trans (first f x) (ahead f x)) g.interval.2.2.1)
  have a := (registers f x (code f x) [] (List.append_nil _).symm).1
  dsimp only
  rw [time,after f x _ (Nat.le_of_lt (first f x)),after f x _ v,e,
    g.chain.1,g.chain.2.1,(values f x).2.2]
  exact ⟨(board f x).tap_eq _ _,rfl,a.trans (correct _ _),rfl⟩

end Rule30.Copper.GuardAtlas
