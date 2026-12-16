import Rule30.CouplerBeaconFixed

/-! A comma in the literal cyclic head stream. Aligned pairs in
a middle generation never carry an X, and every Y starts at
least twelve bits before the end. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def pair (w : Word) (i : Nat) := w[i]?=some true ∨ w[i+1]?=some true
def Y (b : Bool) := record (some b)
def Z := record none

theorem skip (u v : Word) (i : Nat) :
    pair (u++v) (u.length+i) ↔ pair v i := by
  rw [pair,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show u.length+i-u.length=i by omega,show u.length+i+1-u.length=i+1 by omega]
  rfl

theorem initial (u v : Word) {i : Nat} (l : i+1<u.length) :
    pair (u++v) i ↔ pair u i := by
  rw [pair,List.getElem?_append_left (by omega),List.getElem?_append_left l];rfl

structure Tagged (w : Word) : Prop where
  aligned : w.length%4=0
  dark : ∀ i, i%4=0 → i<w.length → ¬pair w i
  late : ∀ i, i%4=0 → i<w.length → pair w (i+2) → i+12≤w.length
  last : ∃i,w.length=i+12 ∧ pair w (i+2)

theorem prefixTag {u v : Word} (g : Tagged v) (l : u.length%4=0)
    (d : ∀i,i%4=0 → i<u.length → ¬pair u i) : Tagged (u++v) := by
  have k := g.aligned
  obtain ⟨j,a,b⟩ := g.last
  refine ⟨by rw [List.length_append];omega,?_,?_,u.length+j,by rw [List.length_append];omega,?_⟩
  · intro i h m
    rw [List.length_append] at m
    by_cases t : i<u.length
    · rw [initial _ _ (by omega)]
      exact d i h t
    rw [show i=u.length+(i-u.length) by omega,skip]
    exact g.dark _ (by omega) (by omega)
  · intro i h m
    rw [List.length_append] at m ⊢
    by_cases t : i<u.length
    · intro _;omega
    rw [show i+2=u.length+(i-u.length+2) by omega,skip]
    intro y
    have := g.late (i-u.length) (by omega) (by omega) y
    omega
  rw [Nat.add_assoc,skip];exact b

theorem tagged (b : Bool) : Tagged (Y b++Z) := by
  have t : (Y b++Z).length=12 := by cases b <;> rfl
  refine ⟨by rw [t],?_,?_,0,t,?_⟩
  · intro i h l
    rcases (show i=0 ∨ i=4 ∨ i=8 by omega) with rfl|rfl|rfl <;>
      cases b <;> simp [pair,Y,Z,record]
  · intro i h l
    rcases (show i=0 ∨ i=4 ∨ i=8 by omega) with rfl|rfl|rfl <;>
      cases b <;> simp [pair,Y,Z,record]
  cases b <;> simp [pair,Y,Z,record]

theorem consY {v : Word} (g : Tagged v) (b : Bool) : Tagged (Y b++v) := by
  have t : (Y b).length=8 := by cases b <;> rfl
  apply prefixTag g (by rw [t])
  intro i h l
  rcases (show i=0 ∨ i=4 by omega) with rfl|rfl <;>
    cases b <;> simp [pair,Y,record]

end Rule30.Coupler.Gate
