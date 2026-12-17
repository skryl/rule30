import Rule30.BobbinHingeSubstitution

/-! Each generated operand can be varied independently on any pre-exit sweep, without changing the scheduled time of the next pair. This is a source-level one-sweep intervention. -/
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

theorem ordinary (m : Nat) (h : m+1<rounds q.laps) :
    let t := tickAt q f x m
    let i := stage m
    let w := line source (seed q f x) t
    phase t=phi i ∧ tickAt q f x (m+1)=t+w.length ∧
      ∃v,w=cell i false (f x,true)++v := by
  obtain ⟨_,p,e⟩ := Counter.Coda.runs q.laps q.program (f x) (m+1) (Nat.le_of_lt h)
  rw [Counter.Exit.entry,if_neg (by omega),Counter.Exit.index] at p
  have a : Counter.Exit.gap (m+1)=false := by simp [Counter.Exit.gap]
  rw [Counter.Exit.index,a] at e
  change line source (base q (f x)) _=_ at e
  dsimp only
  rw [tickAt,tickAt,aligned,p,tracks q f x (readyAt q _),e]
  refine ⟨rfl,?_,_,rfl⟩
  rw [Counter.Coda.date,a,List.length_append,Counter.cellLength,Nat.add_assoc]

private theorem branch {t u : Nat} {i : Index} {c : Pair} {v : Word}
    (a : phase t=phi i) (b : u=t+(cell i false c++v).length)
    (d : Pair) (y : Word) (h : line source y t=replace (cell i false c++v) i [] d) :
    field y (t+low i)=some d.2 ∧ field y (t+high i)=some d.1 ∧
    field y (u+low (i+1))=some (inc d).2 ∧ field y (u+high (i+1))=some (inc d).1 := by
  have e := Fifo.produced y t
  rw [Fifo.read,h,a,show (replace (cell i false c++v) i [] d).length=
    (cell i false c++v).length by simp only [replace,List.length_set],←b] at e
  have g : line source y u=Counter.output (phi i) (replace (cell i false c++v) i [] d) := e
  obtain ⟨j,k⟩ := localCarry i c d v
  obtain ⟨m,_⟩ := List.getElem?_eq_some_iff.mp j
  obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp k
  have r := Counter.dates i
  have z : (cell i false c++v).length=12765+v.length := by
    rw [List.length_append,Counter.cellLength];rfl
  have u1 : low i<(replace (cell i false c++v) i [] d).length := by
    simp only [replace,List.length_set];omega
  have u2 : high i<(replace (cell i false c++v) i [] d).length := by
    simp only [replace,List.length_set];omega
  rw [peek g _ m,peek g _ n,peek h _ u1,peek h _ u2]
  refine ⟨?_,?_,j,k⟩
  · simp only [replace,show Counter.work []=0 from rfl,Nat.zero_add]
    exact List.getElem?_set_self (by rw [List.length_set];omega)
  simp only [replace,show Counter.work []=0 from rfl,Nat.zero_add]
  rw [List.getElem?_set_ne (by omega),List.getElem?_set_self (by omega)]

theorem variations (m : Nat) (h : m+1<rounds q.laps) (d : Pair) :
    let t := tickAt q f x m
    let z := replace (line source (seed q f x) t) (stage m) [] d
    (∃y,line source y t=z) ∧ ∀y,line source y t=z →
      field y (lowAt q f x m)=some d.2 ∧ field y (highAt q f x m)=some d.1 ∧
      field y (lowAt q f x (m+1))=some (inc d).2 ∧
      field y (highAt q f x (m+1))=some (inc d).1 := by
  obtain ⟨a,b,v,r⟩ := ordinary q f x m h
  rw [r] at b
  dsimp only
  rw [r]
  exact ⟨⟨_,(Fifo.Spool.restart _ _ 0).1⟩,branch a b d⟩


end Rule30.ForwardLoom.Bobbin.Hinge
