import Rule30.ForwardLoomSpindleCircuitTape

/-! The same 49-visit period can recirculate its output through
arbitrarily many quiet Bobbin evaluations. At each handoff site 7
is precisely the answer, site 4 is a second copy, and site 6 holds
the previously independent third bit. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Holly.Home.Nine
open HiddenTile.Ivy.Fifo (line)
open Bobbin (source stride)
open Bobbin.Logic (pair)

def stage (s : Slots) : Nat → Slots
  | 0 => s
  | n+1 => next (stage s n)

def forever : Program := fun k => pass false (k%7)
def finish (n : Nat) : Program := fun k => if k<7*n then forever k else pass true (k-7*n)
def steps (n : Nat) := 7*n+8

variable {p : Program} {x : Row} {s : Slots} {k n : Nat}

theorem split (p q : Program) (s : Slots) (k n : Nat) (h : ∀j,j<n → p (k+j)=q j) :
    eval p s (k+n)=eval q (eval p s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,eval,eval,h _ (by omega),ih (fun j u => h j (by omega))]

theorem repeatWithin (s : Slots) (n : Nat) (l : k≤7) :
    eval forever s (7*n+k)=eval (pass false) (eval forever s (7*n)) k := by
  apply split
  intro j h
  rw [forever,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem repeated (s : Slots) (n : Nat) :
    eval forever s (7*n)=stage s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,repeatWithin _ _ (Nat.le_refl 7),ih,(done _).1,stage]

theorem within (s : Slots) (n : Nat) (l : k≤7) :
    eval forever s (7*n+k)=eval (pass false) (stage s n) k := by
  rw [repeatWithin s n l,repeated]

theorem earlier (s : Slots) (l : k≤7*n) :
    eval (finish n) s k=eval forever s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eval,eval,finish,if_pos (by omega),ih (by omega)]

theorem later (s : Slots) (n k : Nat) :
    eval (finish n) s (7*n+k)=eval (pass true) (stage s n) k := by
  rw [split _ (pass true) _ (7*n) k (by
    intro j _
    rw [finish,if_neg (by omega),Nat.add_sub_cancel_left]),earlier _ (Nat.le_refl _),repeated]

theorem ready (s : Slots) (n : Nat) :
    eval (finish n) s (steps n)=Nand.pending (nand (stage s n).a (stage s n).b) (stage s n).c := by
  rw [steps,later,(done _).2.2]

theorem clock : Repeats (supplyAt forever) 0 49 := by
  refine ⟨by decide,fun j _ => ?_⟩
  rw [supplyAt,supplyAt,forever,forever,show (j+49)/7=j/7+7 by omega,Nat.add_mod_right,
    show (j+49)%7=j%7 by omega]

def observe (x : Row) (k : Nat) := read (run x (stride*k))

theorem Loaded.fed (g : Loaded x forever s) (n : Nat) :
    let v := observe x (7*n)
    let w := observe x (7*(n+1))
    w=next v ∧ (w.c=true ↔ line source (pair v.a v.b) 35=[]) := by
  simp only [observe,g.read,repeated,stage]
  exact ⟨trivial,vacant _⟩

theorem Loaded.tape (g : Loaded x forever s) (n : Nat) (j : Fin 7) :
    let v := observe x (7*n)
    let w := observe x (7*n+j.val)
    w.c=v.c ∧ queue j.val w=line source (pair v.a v.b) (5*j.val) := by
  simp only [observe,g.read,within _ _ (Nat.le_of_lt j.isLt),repeated]
  exact lookup false _ _

theorem repeating (s : Slots) :
    let x := Pins.board (supplyAt forever) s
    Loaded (run x Pins.delay) forever s ∧ ∃m n,0<n ∧ HiddenTile.Birch.Exterior x m n := by
  have g := Pins.ready (supplyAt forever) s
  exact ⟨g.arrival,g.periodic clock⟩

end Rule30.ForwardLoom.Spindle.Circuit
