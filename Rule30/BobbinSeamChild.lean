import Rule30.BobbinSeamSafe

/-! A child has a unique producing command and a unique offset in its appendant. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seam
open Action (act below rep)
open Pops (steps)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

open HiddenTile.Ivy.Fifo (Word line)

variable {w w' : Word} {t : Nat} {x y z C : Tape} {p q : Digit} {j k m n : Nat}

open Rotor.Front.Pair.Compass
open Queue.Binary (age body)
open Copper.GuardDuet (Board)
open QueueVeto.Frontier.Trace (edit)

variable (A : Hinge.Test) (u : Word) {i : Nat}


def child (w : Word) (i k : Nat) := Pops.frontier w i+k

structure Child (w : Word) (i k j : Nat) : Prop where
  head : (line source w i).head?=some true
  high : (birth (phase i))[k]?=some true
  emitted : child w i k=j

theorem Child.between (c : Child w i k j) :
    i<j ∧ Pops.frontier w i≤j ∧ j<Pops.frontier w (i+1) := by
  obtain ⟨h,g,rfl⟩ := c
  have l := (List.getElem?_eq_some_iff.mp g).choose
  cases e : line source w i with
  | nil => rw [e] at h;cases h
  | cons b v =>
    rw [e,List.head?_cons,Option.some.injEq] at h
    subst b
    unfold child Pops.frontier
    rw [e,transition _ _ e,if_pos rfl,List.length_append,List.length_cons]
    omega

theorem Child.separate {l m : Nat} (c : Child w i k j) (d : Child w l m n) (e : i<l) :
    j<n := Nat.lt_of_lt_of_le c.between.2.2
      (Nat.le_trans (Pops.frontier.mono w e) d.between.2.1)

theorem Child.unique {l m : Nat} (c : Child w i k j) (d : Child w l m j) :
    i=l ∧ k=m := by
  have b : i=l := by
    rcases Nat.lt_trichotomy i l with r|r|r
    · exact False.elim (Nat.lt_irrefl j (c.separate d r))
    · exact r
    exact False.elim (Nat.lt_irrefl j (d.separate c r))
  subst l
  exact ⟨rfl,Nat.add_left_cancel (c.emitted.trans d.emitted.symm)⟩

theorem High.emit (h : High w i p) (k : Nat) (e : (birth p)[k]?=some true) :
    Child w i k (child w i k) := ⟨h.head,by rw [h.phaseAt,e],rfl⟩

theorem Child.link (c : Child (A.input u) i k j) :
    Generated A u i k j true ∧ Pulse A u i (j+1) := by
  refine ⟨traceBirth _ _ c.head c.high c.emitted,?_⟩
  have h := c.head
  cases e : line source (A.input u) i with
  | nil => rw [e] at h;cases h
  | cons b v =>
    rw [e,List.head?_cons,Option.some.injEq] at h
    subst b
    rw [←c.emitted]
    exact (writes _ _ e k (List.getElem?_eq_some_iff.mp c.high).choose).mpr rfl

theorem Child.descends (c : Child w i k j) (a : Stable w i)
    (d : phase (4+k)=q) :
    High w j q ∧ (read w i).ones.length+(if phase i=4 then 1 else 0)≤(read w j).ones.length := by
  have b := c.between.1
  obtain ⟨l,v⟩ := nextHigh a c.head
  have f := l.later b
  refine ⟨⟨f.1,?_,?_⟩,v ▸ f.2⟩
  · have h := c.head
    cases e : line source w i with
    | nil => rw [e] at h;cases h
    | cons t z =>
      rw [e,List.head?_cons,Option.some.injEq] at h
      subst t
      obtain ⟨r,b'⟩ := List.getElem?_eq_some_iff.mp c.high
      have g := List.take_append_drop k (birth (phase i))
      rw [List.drop_eq_getElem_cons r,b'] at g
      have y : line source w (i+1)=
          (z++(birth (phase i)).take k)++true::(birth (phase i)).drop (k+1) := by
        rw [transition _ _ e,if_pos rfl,List.append_assoc,g]
      have m := sweep y
      rw [List.length_append,List.length_take,Nat.min_eq_left (Nat.le_of_lt r)] at m
      have x := c.emitted
      rw [child,Pops.frontier,e,List.length_cons] at x
      rw [show j=i+1+(z.length+k) by omega,m];rfl
  rw [←c.emitted,child]
  have l := Pops.frontier.phaseAt w i
  rw [a.1] at l
  apply Eq.trans _ d
  apply Fin.ext
  have z : Pops.frontier w i%5=4 := congrArg Fin.val l
  change (Pops.frontier w i+k)%5=(4+k)%5
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Seam
