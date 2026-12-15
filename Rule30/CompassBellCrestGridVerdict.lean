import Rule30.CompassBellCrestGridExec

/-!
Each input side occupies 2^h slots. The common comparison
command uses exactly the old upper bound at all operands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Pulse (Word)

theorem reaches (h : Nat) (u : Slots) (v : Word) :
    Trip (tape h u v) (cap h u.length v.length-15) (tape 0 (walk h u) (expand h v)) := by
  induction h generalizing u v with
  | zero => exact ⟨rfl,fun _ l => by rw [cap] at l;omega⟩
  | succ h ih =>
    have z := (trip (moves h u v)).join (ih (half false u) (grow v))
    rw [length,growth,tapeLength] at z
    have q := (capBound h u.length (2*v.length)).1
    rw [cap,show ∀ k,k+cap h u.length (2*v.length)-15=
      k+(cap h u.length (2*v.length)-15) from fun _ => by omega,walk,expand]
    exact z

def slab (h m : Nat) (b : Bool) := List.replicate m (some b)++List.replicate (2^h-m) none

theorem clear (m : Nat) (u : Slots) : erase (List.replicate m none++u)=erase u := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,erase,ih]

theorem drop (h m : Nat) (b : Bool) (u : Slots) :
    erase (slab h m b++u)=List.replicate m b++erase u := by
  have z (k : Nat) (w : Slots) :
      erase (List.replicate k (some b)++w)=List.replicate k b++erase w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,erase,ih,List.replicate_succ];rfl
  rw [slab,List.append_assoc,z,clear]

def epoch (h : Nat) := Split.Input.fuel h

structure Input where
  h : Nat
  m : Nat
  n : Nat
  left : m<2^h
  right : n≤2^h

namespace Input
variable (a : Input)
def data := slab a.h a.m true++slab a.h a.n false
def seed := tape a.h a.data [true]
def checkAt := epoch a.h
abbrev hit := a.m<a.n
def atStep := state a.seed

theorem bounded : 15≤a.checkAt ∧ a.checkAt≤Split.Input.fuel a.h :=
  ⟨(capBound _ _ _).1,Nat.le_refl _⟩

theorem span : a.data.length=2*2^a.h := by
  have := a.left
  have := a.right
  simp only [data,slab,List.length_append,List.length_replicate];omega

theorem erased : erase a.data=Rise.pair a.m a.n := by
  rw [data,drop,←List.append_nil (slab a.h a.n false),drop,erase,List.append_nil]
  rfl

theorem projected : erase (walk a.h a.data)=if a.hit then [false] else [] := by
  rw [finish,a.erased]
  exact Split.projected _ _ _ a.left a.right

theorem arrived :
    Trip a.seed (a.checkAt-15) (tape 0 (walk a.h a.data) (expand a.h [true])) := by
  have z := reaches a.h a.data [true]
  rw [a.span] at z
  exact z

theorem first (h : a.hit) : First a.seed a.checkAt := by
  have g := a.projected
  rw [if_pos h] at g
  have z := a.arrived.arrive (terminal _ _ g)
  rwa [Nat.sub_add_cancel a.bounded.1] at z

theorem quiet (h : ¬a.hit) : Silent a.seed := by
  have g := a.projected
  rw [if_neg h] at g
  apply a.arrived.silent
  apply (trip (finalStep _ _ g)).silent
  exact endless _ (by rw [growth,expanded];have := Nat.two_pow_pos a.h;simp;omega)

theorem verdict : Halts CTS.next target.marked (initial a.seed) ↔ a.hit := by
  constructor
  · rintro ⟨i,m⟩;exact Classical.byContradiction (fun b => a.quiet b i m)
  intro h;exact ⟨_,(a.first h).2⟩

theorem live (j : Nat) (l : j<a.checkAt) : ¬target.marked (a.atStep j) := by
  by_cases h : a.hit
  · exact (a.first h).1 j l
  exact a.quiet h j

end Input
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
