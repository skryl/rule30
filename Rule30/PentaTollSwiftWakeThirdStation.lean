import Rule30.PentaTollSwiftWakeThirdDigit

/-!
Eight stationary copies of one unclocked test. Each reads a
23-cell spatial marker and a single high bit 42 cells east of
its last cell. The observed interval through the eighth candidate
is part of the proof and is not a gate on the recognizer.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier ZeroReturn.GrowingGate
set_option Elab.async false
set_option maxHeartbeats 2600000

def port (k : Nat) : Int := -41-5*↑k
def probe (z : Row) (i : Int) := mark z i ∧ z (i+42)=true
def signal (z : Row) := ∃ k : Fin 8,probe z (port k.val)
def First (z : Nat → Row) (t : Nat) := (∀ u,u<t → ¬signal (z u)) ∧ signal (z t)

def offset (n : Nat) := 16847632+40*n
def hit (n k : Nat) := 17690097+40*n+5*k
def board (x : Row) (n : Nat) := move x (offset n)

def present (n : Nat) (x : Row) (b c : Bool) (y : Nat → Row) (t : Nat) (i : Int) :=
  (if delay b c≤t then y (t-delay b c) else ray x t) (i+↑t-↑(offset n))

def West (z : Row) (y : Nat → Row) := ∀ r,Agree 842459 (y r) (ray z r)

variable {x : Row} {y : Nat → Row} {b c : Bool} {t n k : Nat}

theorem clean (x : Row) (n : Nat) (b c : Bool) :
    present n x b c (ray (beginAt x b c))=run (board x n) := by
  funext t i
  have e : (if delay b c≤t then ray (beginAt x b c) (t-delay b c) else ray x t)=ray x t := by
    split
    next h => rw [beginAt,←Carrier.add,Nat.add_sub_of_le h]
    next => rfl
  rw [present,e,board,shift,ray,show i+↑t-↑(offset n)-↑t=i-↑(offset n) by omega]

theorem Initial.quiet (g : Initial x b c) {j : Int} (l : j≤0) (t : Nat) : ¬mark (ray x t) j := by
  have w : Agree 0 x ether := fun i a => (g i (by omega)).trans (Adder.left _ _ i a)
  intro bad
  have p := bad 0 (by decide)
  have q := bad 8 (by decide)
  rw [show j-↑(0:Nat)=j by omega,w.after t _ l] at p
  rw [w.after t _ (by omega),spatial t (j:=j) (i:=j-↑(8:Nat)) (by omega),p] at q
  exact (show Packed.want 0≠Packed.want 8 by decide) q

theorem West.marker (w : West (beginAt x b c) y) (g : Initial x b c)
    (n k t : Nat) (a : t≤hit n 7) :
    mark (present n x b c y t) (port k) ↔ t=hit n k ∧ (t-delay b c)%20=7 := by
  let j := port k+↑t-↑(offset n)
  have bnd : j≤842459 := by unfold j port offset hit at *;omega
  have rel : mark (present n x b c y t) (port k) ↔ mark (ray x t) j := by
    unfold mark
    apply forall_congr'
    intro u
    have e : present n x b c y t (port k-↑u)=ray x t (j-↑u) := by
      rw [present,show port k-↑u+↑t-↑(offset n)=j-↑u by unfold j;omega]
      split
      next h => rw [w _ _ (by omega),beginAt,←Carrier.add,Nat.add_sub_of_le h]
      next => rfl
    rw [e]
  rw [rel]
  have link : j=842424 ↔ t=hit n k := by unfold j port offset hit;omega
  by_cases v : j≤0
  · exact iff_of_false (g.quiet v t) (fun p => by have := link.mpr p.1;omega)
  have u := bounded b c
  have s : 16846960≤t-delay b c := by unfold j port offset at *;omega
  have r := g.transmitted.word s (show 0≤j by omega) (by omega)
  rw [beginAt,←Carrier.add,Nat.add_sub_of_le (show delay b c≤t by omega),link] at r
  exact r

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
