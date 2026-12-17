import Rule30.BobbinHingeMultiplex
import Rule30.ForwardLoomBobbinDuetReset

/-! Two ordinary histories and both one-bit substitutions use exactly the same decoder suffix. The substituted value selects between a surviving destination and exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear.Counter.Coda (entered)
open Fifo.Gear.Counter.Exit (rounds)

def Truth (q : Job) := ∀a b : Bool,∃k,
  turns ⟨4,digits (choose a b)++q.program⟩ k=scan 0 (if b then [] else q.destination)

theorem prepare (n : Nat) (w : Word) (h : ∀i,line source w i≠[]) :
    ∃q : Job,q.laps=n ∧ q.destination=w ∧ Truth q := by
  let d := fun z => scan 0 (if selected z then [] else w)
  obtain ⟨v,m,f⟩ := arbitrary d
  have g (a : Bool) : turns (scan 0 (Fifo.Gear.Counter.Coda.raw n v a)) (rounds n+(8+delay))=
      scan 0 (if a then [] else w) := by
    have q := f (choose a a)
    have z : cost m (choose a a)=8+delay := by
      rw [cost,if_neg (show choose a a≠.down by cases a <;> decide)]
    have u : selected (choose a a)=a := by cases a <;> rfl
    rw [z,←equals,unchanged,←Fifo.Gear.Counter.Exit.digits] at q
    unfold d at q
    rw [u] at q
    rw [Fifo.turns.add,entered]
    exact q
  refine ⟨⟨n,w,v,rounds n+(8+delay),h,g⟩,rfl,rfl,?_⟩
  intro a b
  have z := f (choose a b)
  have u : selected (choose a b)=b := by cases a <;> cases b <;> rfl
  unfold d at z
  rw [u] at z
  exact ⟨_,z⟩

open Fifo.Gear.Counter.Coda (stock)

def suffix (q : Job) := Fifo.children (stock q.laps q.program (rounds q.laps))
def sweep (q : Job) (a b : Bool) := frame a b++suffix q

theorem readAt (q : Job) (a b : Bool) :
    scan 1 (sweep q a b)=⟨4,digits (choose a b)++q.program⟩ := by
  have w : (frame a b).length=12765 := by rw [frame,List.length_set,Fifo.Gear.Counter.cellLength];rfl
  have e : (scan 1 (frame a b)).write=1 := by rw [Fifo.Gear.Counter.atPhase,w];rfl
  have g : scan 1 (suffix q)=⟨4,q.program⟩ := Fifo.Gear.Counter.Coda.final q.laps q.program
  rw [sweep,scan.append,e,equals,g]
  rfl

theorem routed {q : Job} (g : Truth q) {y : Word} {t : Nat} {a b : Bool}
    (p : phase t=1) (e : line source y t=sweep q a b) :
    (∃j,line source y j=[]) ↔ b=true := by
  obtain ⟨k,w⟩ := g a b
  rw [Fifo.Duet.rest y t,Fifo.read,e,p,readAt,Fifo.Depth.drop _ k,w,←Fifo.halt]
  cases b
  · exact iff_of_false (fun ⟨j,u⟩ => q.survives j u) (by decide)
  exact iff_of_true ⟨0,rfl⟩ rfl


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
