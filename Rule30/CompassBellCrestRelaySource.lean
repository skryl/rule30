import Rule30.CompassQueueFlareRelaySource

/-!
Each input block has the form b01. All b's and the final bit are
independent. Every initial symbol is consumed before any mark.
When the initial head is zero, the later block bits followed by
the final bit determine the order of the generated candidates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare.Relay (target program block copies start atStep Active round plus oneMore live)

def blocks (bs : Word) : Word := bs.flatMap block
def tape (b : Bool) (v : Word) (c : Bool) := blocks (b::v) ++ [c]
def product (v : Word) : Word := v.flatMap fun b => if b then block true else [false,true]

def Clear (u : Word) := ∀ j : Nat, u[j]?≠some false
def Fault (b : Bool) (u : Word) : Nat → Prop
  | 0 => b=true
  | j+1 => u[j]?=some false

def FaultAt (b : Bool) (u : Word) (i : Nat) :=
  Fault b u i ∧ ∀ j<i, ¬Fault b u j

def FirstMark (w : Word) (t : Nat) :=
  (∀ j<t, Active (atStep w j)) ∧ target.marked (atStep w t)

theorem lengths (b : Bool) (v : Word) (c : Bool) :
    (tape b v c).length=3*(v.length+1)+1 := by
  have h (u : Word) : (blocks u).length=3*u.length := by
    induction u with
    | nil => rfl
    | cons d u ih =>
      rw [blocks,List.flatMap_cons,List.length_append]
      change 3+(blocks u).length=_
      rw [ih,List.length_cons];omega
  rw [tape,List.length_append,h];rfl

theorem alternatives (b : Bool) (u : Word) :
    (b=false ∧ Clear u) ∨ ∃ i, FaultAt b u i := by
  by_cases f : ∃ i, Fault b u i
  · right
    obtain ⟨i,g⟩ := f
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases z : ∃ j<i, Fault b u j
      · obtain ⟨j,h,d⟩ := z
        exact ih j h d
      exact ⟨i,g,fun j h d => z ⟨j,h,d⟩⟩
  left
  exact ⟨Bool.eq_false_iff.mpr (fun h => f ⟨0,h⟩),fun j h => f ⟨j+1,h⟩⟩

theorem within {b : Bool} {u : Word} {i : Nat} (f : FaultAt b u i) : i≤u.length := by
  cases i with
  | zero => omega
  | succ i =>
    have q : u[i]?=some false := f.1
    by_cases e : i<u.length
    · omega
    rw [List.getElem?_eq_none (by omega)] at q;contradiction

private def RunTo (w : Word) (t : Nat) (r : Word) :=
  atStep w t=Queue.Flare.Relay.start r ∧ ∀ j<t,Active (atStep w j)

private theorem RunTo.after {w r : Word} {t : Nat} (h : RunTo w t r) (j : Nat) :
    atStep w (t+j)=atStep r j := by
  rw [atStep,plus,show iterateSource CTS.next _ t=_ from h.1];rfl

private theorem RunTo.extend {w r : Word} {t : Nat} (h : RunTo w t r)
    {u : Word} {k : Nat} (f : RunTo r k u) : RunTo w (t+k) u := by
  refine ⟨(h.after k).trans f.1,?_⟩
  intro j l
  by_cases early : j<t
  · exact h.2 _ early
  rw [show j=t+(j-t) by omega,h.after]
  exact f.2 _ (by omega)

private theorem RunTo.mark {w r : Word} {t : Nat} (h : RunTo w t r)
    {k : Nat} (f : FirstMark r k) : FirstMark w (t+k) := by
  refine ⟨?_,by rw [h.after];exact f.2⟩
  intro j l
  by_cases early : j<t
  · exact h.2 _ early
  rw [show j=t+(j-t) by omega,h.after]
  exact f.1 _ (by omega)

private theorem front (d : Bool) (w : Word) : FirstMark (d::true::w) 1 := by
  refine ⟨?_,?_⟩
  · intro j h
    rw [show j=0 by omega]
    exact ⟨(by intro e;cases e),fun z => (by have : (0:Nat)=1 := congrArg Fin.val z.1;omega)⟩
  cases d <;> exact ⟨rfl,rfl⟩

private theorem sweep (u w : Word) : RunTo (blocks u++w) (3*u.length) (w++product u) := by
  induction u generalizing w with
  | nil => exact ⟨by simp [product,blocks,atStep,iterateSource],fun _ l => by simp at l⟩
  | cons b u ih =>
    let v := if b then block true else [false,true]
    have h : RunTo (block b++(blocks u++w)) 3 (blocks u++(w++v)) := by
      rw [←List.append_assoc (blocks u)]
      exact round ..
    rw [show blocks (b::u)=block b++blocks u by rfl,List.append_assoc,List.length_cons,
      show 3*(u.length+1)=3+3*u.length by omega,
      show product (b::u)=v++product u by rfl,←List.append_assoc w]
    exact h.extend (ih (w++v))

private theorem found {u : Word} {i : Nat} (w : Word)
    (e : u[i]?=some false) (q : ∀ j<i, u[j]?≠some false) :
    FirstMark (product u++w) (3*i+1) := by
  induction i generalizing u w with
  | zero =>
    cases u with
    | nil => contradiction
    | cons b u =>
      have l : b=false := Option.some.inj e
      subst b
      exact front false (product u++w)
  | succ i ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      have a : b=true := by
        cases b
        · exact False.elim (q 0 (by omega) rfl)
        rfl
      subst b
      have z : RunTo (block true++(product u++w)) 3 ((product u++w)++block true) :=
        round true (product u++w)
      rw [show product (true::u)=block true++product u by rfl,List.append_assoc,
        show 3*(i+1)+1=3+(3*i+1) by omega]
      apply z.mark
      rw [List.append_assoc]
      exact ih _ e (fun j h => q (j+1) (by omega))

theorem generated (b : Bool) (v : Word) (c : Bool) {i : Nat}
    (f : FaultAt b (v++[c]) i) :
    FirstMark (tape b v c) (3*(v.length+1+i)+1) := by
  have h := sweep (b::v) [c]
  rw [List.length_cons] at h
  cases i with
  | zero =>
    have e : b=true := f.1
    subst b
    exact h.mark (front c _)
  | succ i =>
    have e : b=false := Bool.eq_false_iff.mpr (f.2 0 (by omega))
    subst b
    have g : RunTo ([c]++product (false::v)) 3 (product (v++[c])) := by
      rw [product.eq_def (v++[c]),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact round c (product v)
    rw [show 3*(v.length+1+(i+1))+1=(3*(v.length+1)+3)+(3*i+1) by omega]
    apply (h.extend g).mark
    have p := found (u:=v++[c]) (i:=i) [] f.1 (fun j l => f.2 (j+1) (by omega))
    rwa [List.append_nil] at p

private theorem copy {u : Word} (h : Clear u) : product u=copies u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have e : b=true := by
      cases b
      · exact False.elim (h 0 rfl)
      rfl
    subst b
    rw [show product (true::u)=block true++product u by rfl,ih (fun j => h (j+1))]
    rfl

theorem endless (v : Word) (c : Bool) (h : Clear (v++[c])) (j : Nat) :
    Active (atStep (tape false v c) j) := by
  have a := sweep (false::v) [c]
  have g : RunTo ([c]++product (false::v)) 3 (product (v++[c])) := by
    rw [product.eq_def (v++[c]),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact round c (product v)
  have z := a.extend g
  by_cases l : j<3*(false::v).length+3
  · exact z.2 j l
  rw [tape,show j=3*(false::v).length+3+(j-(3*(false::v).length+3)) by omega,
    z.after,copy h,List.length_append,List.length_singleton]
  exact live ..

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
