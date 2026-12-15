import Rule30.WatchHeadCanalCommon

/-! Both inputs perform the same first two Queue moves.
The active decision is on the current head, before the duration
of that head's command can enter the clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
open Compass.Pulse (Word)
open Ruler (frame)
open CTS (Program)

def active : Program := ⟨3,by decide,fun i => if i.val=2 then [true] else []⟩
def copy : Program := ⟨2,by decide,fun i => if i.val=0 then [true] else []⟩

def main : Plan.Target :=
  ⟨active,⟨2,by decide⟩,2,by decide,by
    intro i
    change (if i.val=2 then [true] else []).length≤2
    split <;> decide⟩
def later : Plan.Target :=
  ⟨copy,⟨1,by decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide⟩

variable (n : Nat) (a : Bool)

theorem header : (sender n a).table 1 (sender n a).x=[true] := by
  apply List.ext_getElem
  · simp [Fast.Clock.table]
  intro i hi hj
  have g : i=0 := by simp at hj;omega
  subst i
  simp only [Fast.Clock.table,List.getElem_ofFn]
  change frame (board n a) 1 (site n+62+1+↑(0:Nat))=true
  rw [show site n+62+1+↑(0:Nat)=site n+38+↑(25:Nat) by omega]
  exact ((installed n a).run 1 25).trans (by cases a <;> decide +kernel)

theorem loaded {p : Program} (h : Fast.raw p=[true]) : (sender n a).Loaded p := by
  rw [Fast.Clock.Loaded,h]
  exact header n a

theorem activeTable : (sender n a).Loaded active := loaded n a (by decide +kernel)
theorem copyTable : (sender n a).Loaded copy := loaded n a (by decide +kernel)

def prepared (p : Program) (n : Nat) (a : Bool) :=
  let c := sender n a
  c.RawMove (Fast.shape p) (c.row 0) 3 ∧
  c.RawMove (Fast.shape p) (c.row 3) 24 ∧
  c.E+27=launch 6 [a]

theorem moves {p : Program} (g : (sender n a).Loaded p) : prepared p n a := by
  refine ⟨((sender n a).rawMove g (n:=0) (j:=0) (b:=false) (w:=[false,a]) rfl 3).mpr rfl,
    ((sender n a).rawMove g (n:=3) (j:=3) (b:=false) (w:=[a]) ?_ 24).mpr rfl,?_⟩
  all_goals rw [show (sender n a).E=launch 0 (tape a) from rfl];cases a <;> decide +kernel

theorem twoClocks :
    prepared active n a ∧ prepared copy n a ∧
    (sender n a).P*27=54 ∧
    (sender n a).row 27 ((sender n a).tap 7)=(!a) := by
  refine ⟨moves _ _ (activeTable _ _),moves _ _ (copyTable _ _),rfl,?_⟩
  rw [focus]
  change run (board n a) 54 (site n+38+↑(54:Nat))=_
  rw [show site n+38+↑(54:Nat)=site n+92 by omega,pin]

theorem highest (u : Nat) :
    Rightmost (frame (board n true) u) (frame (board n false) u) (site n+38) := by
  apply Ruler.front
  rw [common]
  constructor
  · rw [flip,trial,if_pos rfl]
    cases board n false (site n+38) <;> decide
  intro i h
  rw [flip,trial,if_neg (by omega)]

theorem current : (sender n a).Mark 3 2 ((sender n a).row 27) ↔ a=true := by
  have h : (sender n a).State (p:=active) ⟨⟨2,by decide⟩,[a]⟩ 27 :=
    ⟨6,rfl,(twoClocks n a).1.2.2⟩
  refine ((sender n a).mark (p:=main) h).symm.trans ?_
  simp [Plan.Target.marked,main]

theorem activeCost (d : Nat) :
    (sender n a).RawMove (Fast.shape active) ((sender n a).row 27) d ↔
      d=(if a then 3136 else 192) := by
  rw [(sender n a).rawMove (activeTable n a) (twoClocks n a).1.2.2]
  cases a <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
