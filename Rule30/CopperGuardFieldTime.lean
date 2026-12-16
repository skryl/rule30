import Rule30.CopperGuardFieldSweep

/-!
Ordinary binary command counts. The third sweep ends at
V = 11N+1+20C. V depends on the independent second word.
At V the new tape is a string of X records followed by zeros.
-/
namespace Rule30.Copper.GuardField
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick)
open ForwardLoom.Bobbin (source X Y copies)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)
open GuardBobbin (Q zeros blocks five)

def base (n : Nat) := 11*n+1
def V (n : Nat) (x y : Word) := base n+20*C x y
def F (n : Nat) (x y : Word) := base n+25*C x y
def J (n m u : Nat) := base n+20*noise m u+1
def resultTape (x y : Word) := copies X (5*A x y)++zeros (5*B x y)

theorem output (m n : Nat) :
    children (List.replicate m 2++List.replicate n 3)=copies X m++zeros n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change false::children (List.replicate n 3)=false::zeros n
      rw [show children (List.replicate n 3)=zeros n from ih]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,children,List.flatMap_cons,←children,
      ih,copies,List.append_assoc]
    rfl

variable (a b r : Nat) (x y : Word)

theorem time :
    stamp (input a b r x y) 3=V (span a b r x.length y.length) x y := by
  rw [stamp,input,ForwardLoom.Bobbin.Fifo.time,printedAt,GuardBobbin.printLength,
    (extent a b r x y).1,(extent a b r x y).2]
  unfold V base
  omega

theorem tapeAt :
    line source (input a b r x y) (V (span a b r x.length y.length) x y)=resultTape x y := by
  rw [←time,stamp,produced,ForwardLoom.Bobbin.Fifo.exact,generated]
  exact output _ _

theorem zerosAt (h : true∉x) :
    line source (input a b r x y) (V (span a b r x.length y.length) x y)=zeros (5*C x y) := by
  have e := (empty x y).mpr h
  have z : B x y=C x y := by have := (complement x y).2;omega
  rw [tapeAt,resultTape,e,z];rfl

theorem finish (i : Nat) :
    line source (input a b r x y) i=[] ↔ true∉x ∧ F (span a b r x.length y.length) x y≤i := by
  let n := span a b r x.length y.length
  let t := V n x y
  have f : F (span a b r x.length y.length) x y=t+5*C x y := by unfold F t n V;omega
  have p : 0<C x y := by unfold C extra;omega
  rw [f]
  constructor
  · intro h
    have u := (stop a b r x y).mp ⟨i,h⟩
    refine ⟨u,?_⟩
    by_cases e : t≤i
    · have v := GuardBobbin.drops _ _ _ (zerosAt a b r x y u) (i-t)
      change line source (input a b r x y) (t+(i-t))=_ at v
      rw [Nat.add_sub_of_le e,h] at v
      have d := congrArg List.length v
      rw [List.length_nil,zeros,List.length_replicate] at d
      omega
    have m := ForwardLoom.Bobbin.blank _ i (t-i) h
    rw [Nat.add_sub_of_le (by omega)] at m
    have z : zeros (5*C x y)=[] := (zerosAt a b r x y u).symm.trans m
    have := congrArg List.length z
    rw [zeros,List.length_replicate,List.length_nil] at this
    omega
  rintro ⟨u,l⟩
  have v := GuardBobbin.drops _ _ _ (zerosAt a b r x y u) (i-t)
  change line source (input a b r x y) (t+(i-t))=_ at v
  rw [Nat.add_sub_of_le (by omega),show 5*C x y-(i-t)=0 by omega] at v
  exact v

theorem alive (i : Nat) :
    live source (input a b r x y) i ↔ true∈x ∨ i≤F (span a b r x.length y.length) x y := by
  constructor
  · intro e
    by_cases h : true∈x
    · exact Or.inl h
    exact Or.inr (Nat.le_of_not_gt fun g => e _ g ((finish _ _ _ _ _ _).mpr ⟨h,Nat.le_refl _⟩))
  intro h j l z
  obtain ⟨u,v⟩ := (finish a b r x y j).mp z
  exact h.elim u (by omega)

end Rule30.Copper.GuardField
