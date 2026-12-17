import Rule30.BobbinHingeBranch

/-! Changing the preceding phase-two low alone reverses the later phase-three test at the scheduled command. The substitution acts on a generated source sweep, with the rest of the tape held fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear
open Fifo.Gear.Ring (Pair stage)
open Fifo.Gear.Counter (low high inc cell replace)
open Fifo.Gear.Counter.Exit (rounds)
variable (q : Job) (f : Word → Bool) (x : Word)

def pen := 4*q.laps+2

theorem penPhase : stage (pen q)=3 ∧ stage (pen q+1)=0 := by
  have a : stage (pen q+1)=0 := by
    have b := Counter.Exit.wrap q.laps
    rw [show rounds q.laps=pen q+1+1 by unfold rounds pen;omega,Counter.Exit.index] at b
    exact b
  exact ⟨(by decide : ∀i : Index, i+1=0 → i=3) _ a,a⟩

theorem scheduled : highAt q f x (pen q+1)=control q f x.length := by
  rw [highAt,tickAt,show pen q+1+1=rounds q.laps by unfold rounds pen;omega,
    (penPhase q).2,Nat.add_assoc]
  rfl

theorem penultimate :
    let m := pen q
    let p := task q f
    let t := tickAt q f x m
    let w := line source (seed q f x) t
    let y := w.set (low (stage m)) false
    Command p x (lowAt q f x m) 2 true X ∧
    Command p x (highAt q f x m) 2 (!f x) X ∧
    Command p x (control q f x.length) 3 (f x) [false] ∧
    (∃z,line source z t=y) ∧ ∀z,line source z t=y →
      field z (lowAt q f x m)=some false ∧
      field z (highAt q f x m)=some (!f x) ∧
      field z (control q f x.length)=some (!f x) := by
  let m := pen q
  let w := line source (seed q f x) (tickAt q f x m)
  have l : m+1<rounds q.laps := by unfold m pen rounds;omega
  have a := operating q f x m l
  have h : Counter.value (f x,true) m=(!f x,true) := by
    rw [←Counter.state,(penPhase q).1]
    cases f x <;> rfl
  rw [h] at a
  have b := a.2.input
  change field (seed q f x) (tickAt q f x m+high (stage m))=some (!f x) at b
  have e : high (stage m)<w.length := by
    obtain ⟨_,_,v,g⟩ := ordinary q f x m l
    unfold w
    rw [g,List.length_append,Counter.cellLength,show Counter.size false=12765 from rfl]
    have := Counter.dates (stage m)
    omega
  rw [peek (show line source (seed q f x) (tickAt q f x m)=w from rfl) _ e] at b
  have u : w.set (high (stage m)) (!f x)=w := by
    rw [List.getElem?_eq_getElem e] at b
    rw [←Option.some.inj b,List.set_getElem_self e]
  have r : replace w (stage m) [] (!f x,false)=w.set (low (stage m)) false := by
    simp only [replace,show Counter.work []=0 from rfl,Nat.zero_add,u]
  have v := variations q f x m l (!f x,false)
  dsimp only at v
  rw [r,scheduled] at v
  refine ⟨a.1,a.2,decision _ _ _,v.1,?_⟩
  intro z g
  obtain ⟨h1,h2,_,h4⟩ := v.2 z g
  rw [show (inc (!f x,false)).1=(!f x) by cases f x <;> rfl] at h4
  exact ⟨h1,h2,h4⟩


end Rule30.ForwardLoom.Bobbin.Hinge
