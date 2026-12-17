import Rule30.BobbinHingeTruth

/-! At the actual command, keep the full remaining queue fixed. Substituting either value of the head decides between real exhaustion and perpetual survival of the original five source. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def prefixAt (a : Bool) := (cell 0 false (a,true)).take 8377
def suffixAt (q : Job) (a : Bool) :=
  ((cell 0 false (a,true)).drop 8378++suffix q)++Fifo.children (scan 1 (prefixAt a)).ones

private theorem fixedHead (q : Job) (a b : Bool) {t : Nat} {w : Word} (p : phase t=1)
    (e : line source w t=sweep q a b) :
    line source w (t+8377)=b::suffixAt q a := by
  have l : 8377<(cell 0 false (a,true)).length := by rw [Fifo.Gear.Counter.cellLength];decide
  rw [sweep,frame,List.set_eq_take_append_cons_drop,if_pos l,List.append_assoc,List.cons_append] at e
  have g := Fifo.sweep e
  rw [List.length_take_of_le (Nat.le_of_lt l),p,List.cons_append] at g
  exact g

def atLast (q : Job) (f : Word → Bool) (x : Word) := offset q f x.length+final q

theorem printed (q : Job) (f : Word → Bool) (x : Word) :
    let t := atLast q f x
    phase t=1 ∧ control q f x.length=t+8377 ∧
    line source (seed q f x) t=sweep q (f x) (f x) := by
  obtain ⟨_,a,b⟩ := Fifo.Gear.Counter.Coda.fourth q.laps q.program (f x)
  change phase (final q)=1 at a
  dsimp only
  rw [atLast,aligned,a,tracks q f x (enough q),control,probe,Nat.add_assoc,sweep,unchanged]
  exact ⟨rfl,rfl,b⟩

theorem counterfactual {q : Job} (g : Truth q) (f : Word → Bool) (x : Word) :
    let j := control q f x.length
    let u := suffixAt q (f x)
    line source (seed q f x) j=f x::u ∧
    ∀b : Bool,(∃y,line source y j=b::u) ∧
      ∀y,line source y j=b::u → ((∃k,line source y k=[]) ↔ b=true) := by
  obtain ⟨p,j,h⟩ := printed q f x
  dsimp only
  rw [j]
  refine ⟨fixedHead q _ _ p h,?_⟩
  intro b
  let y := zeros (atLast q f x)++sweep q (f x) b
  have e : line source y (atLast q f x)=sweep q (f x) b := (Fifo.Spool.restart _ _ 0).1
  have m := fixedHead q _ _ p e
  refine ⟨⟨y,m⟩,?_⟩
  intro z u
  have same : Fifo.read z (atLast q f x+8377)=Fifo.read y (atLast q f x+8377) := by
    rw [Fifo.read,Fifo.read,u,m]
  rw [Fifo.Duet.rest z (atLast q f x+8377),same,←Fifo.Duet.rest,routed g p e]


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
