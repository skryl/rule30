import Rule30.ForwardLoomBobbinSpoolBirth

/-! Each renewed Y really does fire a fresh P command. The tape
between its creation and reuse evolves under Bobbin's ordinary
one-bit rule with no intermediate replacement. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open HiddenTile.Ivy.Fifo (Word line tick table)
open Action (act below)

def date (x : Word) (k : Nat) := stamp x (2+(4*k+3))
def reply (x : Word) (t : Nat) (u z : Tape) :=
  let s := t+(line source x t).length
  let d := children (past u)
  let r := s+d.length+2
  issued x t 1 ∧ line source x s=d++Y++children z ∧
  s≤r ∧ r<s+(line source x s).length ∧ phase r=0 ∧
  ∃w,line source x r=true::w ∧ line source x (r+1)=w++P

theorem answer {x : Word} {t : Nat} {u z : Tape} (a : safe false u)
    (g : read x t=⟨4,past u++1::z⟩) : reply x t u z := by
  let s := t+(line source x t).length
  let d := children (past u)
  have f : phase s=4 := by
    rw [show s=_ from rfl,←scan.write,←read,g]
  have p : phase (s+d.length)=3 := by
    rw [←scan.write,f]
    exact congrArg State.write (origin u a)
  have h : line source x s=d++Y++children z := by
    have v := produced x t
    rw [g,children] at v
    change _=List.flatMap birth (past u++1::z) at v
    rw [List.flatMap_append,List.flatMap_cons] at v
    rw [List.append_assoc]
    exact v
  have e := sweep (x:=d) (y:=Y++children z)
    (w:=x) (t:=s) (by rw [h,List.append_assoc])
  have j : phase (s+d.length+2)=0 := by
    change phase (s+d.length+1+1)=_
    rw [phase.add,phase.add,p]
    rfl
  have y : table source (s+d.length+2)=P := by
    change birth (phase _)=_
    rw [j];rfl
  change issued x t 1 ∧ line source x s=d++Y++children z ∧
    s≤s+d.length+2 ∧ s+d.length+2<s+(line source x s).length ∧
    phase (s+d.length+2)=0 ∧ _
  refine ⟨write (by rw [g]),h,by omega,?_,j,?_⟩
  · rw [h,List.length_append,List.length_append,show Y.length=5 by rfl]
    omega
  have v : ∃w,line source x (s+d.length+2)=true::w := by
    change ∃w,line source x (s+d.length+1+1)=true::w
    rw [tick,tick,e]
    exact ⟨_,rfl⟩
  obtain ⟨w,l⟩ := v
  exact ⟨w,l,by rw [tick,l,y];rfl⟩

variable {u v t : Tape} {n k : Nat}

theorem Ready.response (g : Ready t n) (a : safe false u) (b : safe true v) (l : k<n) :
    let x := input (span u v++t)
    reply x (date x k) (westAt u k) (rest (eastAt v k) (below t (train k))) := by
  have z := g.stages a b l (j:=3) (by decide)
  rw [atStage,preceding] at z
  exact answer (current a b k).2.1 z

theorem generated (a : safe false u) (b : safe true v) (l : k<n) :
    let x := board u v n
    reply x (date x k) (westAt u k) (rest (eastAt v k) (below (reserve n) (train k))) :=
  (prepared n).response a b l

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
