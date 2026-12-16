import Rule30.BobbinWeftDistinct

/-! The independent table pass and the queue head are both physical.
The station commits before it can see the return of the accepting X.
Two single-cell edits below are diagnostics on changed trajectories. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
open Watched.Control.Motion.Duet (Map compute second)
open Watched.Control.Motion.Duet renaming first → primary
open QueueVeto.Frontier.Trace (edit)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

def instant (n : Nat) := (rig p x y.length).instant n-date p x y 0
def station (n : Nat) := (rig p x y.length).site n-(rig p x y.length).shift
def crossing := (rig p x y.length).visit-date p x y 0
def triggerAt := (rig p x y.length).trigger-date p x y 0

theorem registers (u v : List Map) (e : Copper.GuardAtlas.code p.accept x=u++v) :
    let z := run (row p x y) (instant p x y u.length)
    let k := station p x y v.length
    z (k+4)=primary (compute u 0) ∧ z (k+36)=second (compute u 0) := by
  have h : date p x y 0≤(rig p x y.length).instant u.length :=
    Nat.le_trans (Nat.le_of_lt (early p x y)) (Nat.le_add_right _ _)
  dsimp only
  rw [instant,later _ _ _ _ h]
  exact (rig p x y.length).intermediate u v e

theorem times :
    let b := rig p x y.length
    date p x y 0<date p x y (launch p x y) ∧
    date p x y (launch p x y)<b.opening ∧ b.opening<b.visit ∧ b.visit<b.trigger := by
  have h := (matched p x y).interval
  have g := h.2.1
  rw [←h.1] at g
  refine ⟨?_,g,h.2.2⟩
  exact (matched p x y).ordered _ _ (by unfold launch index lead;omega)
      (show index p x.length y.length≤index p x.length y.length+1 by omega)

theorem firstContact :
    let b := rig p x y.length
    let j := launch p x y
    let K := (Copper.GuardAtlas.code p.accept x).length
    (clock p x y).tap (j+1)=b.pin ∧ view p x y j b.pin=(!p.accept x) ∧
    run (row p x y) (instant p x y K) (station p x y 0+4)=p.accept x ∧
    run (row p x y) (crossing p x y) (b.point b.visit b.pin)=(!p.accept x) := by
  have g := matched p x y
  have d : date p x y (launch p x y)=(rig p x y.length).tick (seed p x y) := g.launch
  have u := times p x y
  have v : date p x y 0≤(rig p x y.length).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x y) u.2.2.1)
  have a := (registers p x y (Copper.GuardAtlas.code p.accept x) [] (List.append_nil _).symm).1
  dsimp only
  rw [view,window,now,time,later _ _ _ _ (Nat.le_of_lt u.1),crossing,later _ _ _ _ v,d,
    g.chain.1,g.chain.2.1,Board.bad,(labels _ _ _).1]
  exact ⟨(rig p x y.length).tap_eq _ _,rfl,a.trans (Copper.GuardAtlas.correct _ _),rfl⟩

theorem commit (q : p.accept x=true) :
    time p x y (launch p x y)<crossing p x y ∧ crossing p x y<triggerAt p x y ∧
    triggerAt p x y+72<time p x y (launch p x y+1) := by
  have g := times p x y
  dsimp only at g
  have v := fired p x y q
  unfold time crossing triggerAt launch at *
  omega

def flip (t : Nat) := edit (row p x y) (t-date p x y 0)
  ((rig p x y.length).point t (rig p x y.length).pin)

theorem translated (t : Nat) (e : date p x y 0≤t) (u : Nat) :
    flip p x y t u=(rig p x y.length).changeAt t (date p x y 0+u) := by
  rw [flip,Board.changeAt,edit,edit,later _ _ _ _ e]
  by_cases g : u<t-date p x y 0
  · rw [if_pos g,if_pos (by omega),origin,←run_add]
  rw [if_neg g,if_neg (by omega),show u-(t-date p x y 0)=date p x y 0+u-t by omega]

theorem altered :
    let b := rig p x y.length
    flip p x y (date p x y (launch p x y)) (crossing p x y) (b.point b.visit b.pin)=p.accept x := by
  have v : date p x y 0≤(rig p x y.length).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x y) (times p x y).2.2.1)
  have d : date p x y (launch p x y)=(rig p x y.length).tick (seed p x y) := (matched p x y).launch
  dsimp only
  rw [translated _ _ _ _ (Nat.le_of_lt (times p x y).1),crossing,Nat.add_sub_of_le v,d]
  exact (matched p x y).chain.2.2.trans (by rw [Board.bad,(labels _ _ _).1,Bool.not_not])

theorem blocked (u : Nat) : ¬Watched.alarm.fires (flip p x y (rig p x y.length).visit u) := by
  have v : date p x y 0≤(rig p x y.length).visit :=
    Nat.le_of_lt (Nat.lt_trans (early p x y) (times p x y).2.2.1)
  rw [translated _ _ _ _ v]
  exact (rig p x y.length).suppressed _

end Rule30.ForwardLoom.Bobbin.Weft
