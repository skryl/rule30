import Rule30.PairSupply
import Rule30.PairN00
import Rule30.PairN01
import Rule30.PairN10
import Rule30.PairN11
import Rule30.PairT00
import Rule30.PairT01
import Rule30.PairT10
import Rule30.PairT11

/-!
The two operators act on unmodified cells. NAND shifts the old X
into Y and writes the NAND of X and Y into X. The short command
toggles Y and leaves X unchanged. An arbitrary sequence of commands
survives in the same initial row.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler

theorem cert (c : Bool) (s : State) : Cert c s := by
  cases c <;> rcases s with ⟨_|_,_|_⟩
  · exact N00.pass
  · exact N01.pass
  · exact N10.pass
  · exact N11.pass
  · exact T00.pass
  · exact T01.pass
  · exact T10.pass
  · exact T11.pass

def cost (f : Bool → Nat) (p : Program) : Nat → Nat
  | 0 => 0
  | n+1 => cost f p n + f (p n)

def stage (p : Program) (y : Row) (n : Nat) :=
  shift (frame y (cost duration p n)) (-↑(cost width p n))

def site (p : Program) (n : Nat) :=
  (-2456:Int)-↑(cost width p n)+↑(cost duration p n)

def state (p : Program) (s : State) : Nat → State
  | 0 => s
  | n+1 => act (p n) (state p s n)

def sample (y : Row) (t : Nat) (j : Int) : State := (run y t j,run y t (j+34))

theorem stage_zero (p : Program) (y : Row) : stage p y 0=y := by
  funext j;simp [stage,cost,origin,shift]

theorem stage_next (p : Program) (y : Row) (n : Nat) :
    stage p y (n+1)=shift (frame (stage p y n) (duration (p n))) (-↑(width (p n))) := by
  rw [stage,stage,cost,cost,add,move]
  funext j;unfold shift;congr 1;omega

variable {p : Program} {n : Nat} {s : State} {y : Row}

theorem Active.orbit (h : Active p 0 s y) (n : Nat) :
    Active p n (state p s n) (stage p y n) := by
  induction n with
  | zero => rw [stage_zero,state];exact h
  | succ n ih => rw [stage_next,state];exact ih.next cert

theorem Active.command (h : Active p n s y) : y (-2485)=p n := by
  rw [h.2 _ (by decide),show Pulse.address (-2485)=27 by decide,material,
      dif_pos (by cases p n <;> decide)]
  cases p n <;> decide +kernel

theorem read (h : Active p 0 s y) (n : Nat) :
    sample y (cost duration p n) (site p n)=state p s n ∧
    run y (cost duration p n) (site p n-29)=p n := by
  have u := h.orbit n
  obtain ⟨a,b⟩ := u.1.read
  have c := u.command
  unfold stage shift frame at a b c
  rw [show (-2456:Int)+ -↑(cost width p n)+↑(cost duration p n)=site p n by unfold site;omega] at a
  rw [show (-2422:Int)+ -↑(cost width p n)+↑(cost duration p n)=site p n+34 by unfold site;omega] at b
  rw [show (-2485:Int)+ -↑(cost width p n)+↑(cost duration p n)=site p n-29 by unfold site;omega] at c
  exact ⟨Prod.ext a b,c⟩

theorem feedback (h : Active p 0 s y) (n : Nat) :
    sample y (cost duration p (n+1)) (site p (n+1)) =
      act (run y (cost duration p n) (site p n-29))
        (sample y (cost duration p n) (site p n)) := by
  rw [(read h _).1,(read h _).1,(read h _).2,state]

def loop : Program := fun _ => false

theorem normal (n : Nat) :
    cost duration loop n=1560*n ∧ cost width loop n=1963*n ∧ site loop n= -2456-403*n := by
  have e : cost duration loop n=1560*n ∧ cost width loop n=1963*n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [cost,cost,ih.1,ih.2,show duration (loop n)=1560 by rfl,show width (loop n)=1963 by rfl]
      constructor <;> omega
  exact ⟨e.1,e.2,by rw [site,e.1,e.2];omega⟩

/-- Both current cells become operands of the NAND. The second
new cell stores the old first cell for the following NAND. -/
theorem shift_nand (h : Active loop 0 s y) (n : Nat) :
    let t := 1560*n
    let j : Int := -2456-403*n
    run y (t+1560) (j-403)=!(run y t j && run y t (j+34)) ∧
    run y (t+1560) (j-403+34)=run y t j := by
  dsimp only
  have z := feedback h n
  rw [(read h n).2,(normal n).1,(normal n).2.2,(normal (n+1)).1,(normal (n+1)).2.2,
      show 1560*(n+1)=1560*n+1560 by omega,
      show (-2456:Int)-403*↑(n+1:Nat)= -2456-403*n-403 by omega] at z
  unfold sample act loop at z
  dsimp only [Bool.false_eq_true,if_false] at z
  exact Prod.mk.inj z

end Rule30.Rotor.Front.Pair
