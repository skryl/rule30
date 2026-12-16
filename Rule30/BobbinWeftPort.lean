import Rule30.BobbinWeftControl

/-! A uniform interface to any proven surviving original-five family.
Safety is the exact requirement for the negative route. The gate
does not have to decide anything about the tape it launches. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Fifo (phase)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

theorem Shot.criterion {x v : Word} {j : Nat} (h : Shot x j true false v) :
    (∀i,line source x i≠[]) ↔ (∀i,line source v i≠[]) := by
  refine ⟨?_,h.unlimited⟩
  intro a i z
  apply a (j+3+(v.length+i))
  rw [(h.carries i).2,Nat.add_comm v.length]
  exact Bobbin.blank v i _ z

def vector (m : Nat) (f : Word → Word → Word) : List (Word → Word → Bool) :=
  List.ofFn fun i : Fin m => fun x y => ((f x y)[i.val]?).getD false

theorem vectorEq {m : Nat} {f : Word → Word → Word} {x y : Word} (h : (f x y).length=m) :
    (vector m f).map (fun g => g x y)=f x y := by
  rw [vector]
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn,h]
  intro i _ l
  rw [List.getElem_map,List.getElem_ofFn,List.getElem?_eq_getElem l]
  rfl

def identity (f : Word → Bool) (m : Nat) : Task := array f (vector m (fun _ y => y))

theorem projected (f : Word → Bool) (x y : Word) :
    data (identity f y.length) x y=true::y := by
  rw [data,values]
  exact congrArg (true::·) (vectorEq (f:=fun _ y => y) (x:=x) (y:=y) rfl)

structure Port where
  accept : Word → Bool
  code : Word → Word → Word
  size : Nat
  width : ∀x y,(code x y).length=size
  safe : ∀x y,accept x=false → ∀i,line source (code x y) i≠[]

variable (c : Port) (x y : Word)

def Port.task : Task where
  accept := c.accept
  fields := vector c.size c.code
  raw := true
  safe := by
    intro _ u v e
    rw [vectorEq (c.width u v)]
    exact c.safe u v e

theorem Port.present : values c.task x y=c.code x y := vectorEq (c.width x y)

def Port.offset := launch c.task x y+3

theorem Port.tracks (e : c.accept x=false) (i : Nat) (l : (c.code x y).length≤i) :
    phase (c.offset x y+i)=phase i ∧
    line source (seed c.task x y) (c.offset x y+i)=line source (c.code x y) i := by
  have g := sourceHit c.task x y
  rw [show c.task.accept x=false from e,c.present] at g
  have h : Shot (seed c.task x y) (launch c.task x y) true false (c.code x y) := g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨(h.carries _).1,(h.carries k).2⟩

theorem Port.observed (e : c.accept x=false) (i : Nat) (l : (c.code x y).length≤i) :
    let j := c.offset x y+i
    table source j=table source i ∧
      (∀r v,parsed c.task x y j (now c.task x y j) r v ↔
        j=r ∧ v=line source (c.code x y) i) ∧
      ∀t,¬Watched.alarm.fires (run (row c.task x y) t) := by
  obtain ⟨a,b⟩ := c.tracks x y e i l
  refine ⟨congrArg Fifo.birth a,?_,quiet c.task x y e⟩
  intro r v
  rw [unique _ _ _ (forever c.task x y e _),b]

def Writes (p : Task) (x y : Word) (j : Nat) (b : Bool) :=
  phase j=2 ∧ table source j=X ∧ Head p x y j b ∧
  ∃v,seen p x y j (b::v) ∧ seen p x y (j+1) (v++(if b then X else []))

theorem Port.writes (e : c.accept x=false) {i : Nat} (l : (c.code x y).length≤i)
    (a : phase i=2) {b : Bool} (u : (line source (c.code x y) i).head?=some b) :
    Writes c.task x y (c.offset x y+i) b := by
  obtain ⟨f,z⟩ := c.tracks x y e i l
  have m := forever c.task x y e
  have q := f.trans a
  have r := phaseX q
  rw [←z] at u
  cases t : line source (seed c.task x y) (c.offset x y+i) with
  | nil => rw [t] at u;contradiction
  | cons d v =>
    rw [t] at u
    have k : d=b := Option.some.inj u
    rw [k] at t
    refine ⟨q,r,⟨v,t⟩,v,read _ _ _ (m _) t,read _ _ _ (m _) ?_⟩
    rw [tick,t,r]
    cases b <;> simp [takeOne]

end Rule30.ForwardLoom.Bobbin.Weft
