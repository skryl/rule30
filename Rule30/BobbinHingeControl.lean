import Rule30.BobbinHingeSimulation

/-! The independent table pass and the queue head are both physical.
On an accepting job the first station operation follows exhaustion.
Two single-cell edits below are diagnostics on changed trajectories. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Watched.Control.Motion.Duet (Map compute second)
open Watched.Control.Motion.Duet renaming first → primary
open QueueVeto.Frontier.Trace (edit)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Test) (x : Word)

def instant (n : Nat) := (rig p x).instant n-date p x 0
def station (n : Nat) := (rig p x).site n-(rig p x).shift
def crossing := (rig p x).visit-date p x 0
def triggerAt := (rig p x).trigger-date p x 0

theorem registers (u v : List Map) (e : Copper.GuardAtlas.code p.accept x=u++v) :
    let z := run (row p x) (instant p x u.length)
    let k := station p x v.length
    z (k+4)=primary (compute u 0) ∧ z (k+36)=second (compute u 0) := by
  have h : date p x 0≤(rig p x).instant u.length :=
    Nat.le_trans (Nat.le_of_lt (early p x)) (Nat.le_add_right _ _)
  dsimp only
  rw [instant,later _ _ _ h]
  exact (rig p x).intermediate u v e

theorem firstContact :
    let b := rig p x
    let j := launch p x
    let K := (Copper.GuardAtlas.code p.accept x).length
    (clock p x).tap (j+1)=b.pin ∧ view p x j b.pin=(!p.accept x) ∧
    run (row p x) (instant p x K) (station p x 0+4)=p.accept x ∧
    run (row p x) (crossing p x) (b.point b.visit b.pin)=(!p.accept x) := by
  have g := matched p x
  have d : date p x (launch p x)=(rig p x).tick (p.input x) := g.launch
  have u := times p x
  have v : date p x 0≤(rig p x).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x) u.2.2.1)
  have a := (registers p x (Copper.GuardAtlas.code p.accept x) [] (List.append_nil _).symm).1
  dsimp only
  rw [view,window,now,time,later _ _ _ (Nat.le_of_lt u.1),crossing,later _ _ _ v,d,
    g.chain.1,g.chain.2.1,Board.bad,(labels _ _).1]
  exact ⟨(rig p x).tap_eq _ _,rfl,a.trans (Copper.GuardAtlas.correct _ _),rfl⟩

def flip (t : Nat) := edit (row p x) (t-date p x 0)
  ((rig p x).point t (rig p x).pin)

theorem translated (t : Nat) (e : date p x 0≤t) (u : Nat) :
    flip p x t u=(rig p x).changeAt t (date p x 0+u) := by
  rw [flip,Board.changeAt,edit,edit,later _ _ _ e]
  by_cases g : u<t-date p x 0
  · rw [if_pos g,if_pos (by omega),origin,←run_add]
  rw [if_neg g,if_neg (by omega),show u-(t-date p x 0)=date p x 0+u-t by omega]

theorem altered :
    let b := rig p x
    flip p x (date p x (launch p x)) (crossing p x) (b.point b.visit b.pin)=p.accept x := by
  have v : date p x 0≤(rig p x).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x) (times p x).2.2.1)
  have d : date p x (launch p x)=(rig p x).tick (p.input x) := (matched p x).launch
  dsimp only
  rw [translated _ _ _ (Nat.le_of_lt (times p x).1),crossing,Nat.add_sub_of_le v,d]
  exact (matched p x).chain.2.2.trans (by rw [Board.bad,(labels _ _).1,Bool.not_not])

theorem blocked (u : Nat) : ¬Watched.alarm.fires (flip p x (rig p x).visit u) := by
  have v : date p x 0≤(rig p x).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x) (times p x).2.2.1)
  rw [translated _ _ _ v]
  exact (rig p x).suppressed _

end Rule30.ForwardLoom.Bobbin.Hinge
