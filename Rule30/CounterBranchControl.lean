import Rule30.CounterBranchSecond

/-!
When two protected digits have identical incoming streams, everything
to their west agrees after aligning the digits. In particular every
earlier protected digit must be at the same relative displacement.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x y : Row} {i j k l : Int} {p q t : Nat}

def SameDrive (x y : Row) (j k : Int) :=
  ∀ t, ray x t (j-2)=ray y t (k-2)

theorem past (a : Rail x p j) (b : Rail y p k) (e : SameDrive x y j k) (n : Nat) :
    ∀ t, ray x t (j-1-n)=ray y t (k-1-n) ∧ ray x t (j-2-n)=ray y t (k-2-n) := by
  induction n with
  | zero =>
    intro t
    simp only [Int.natCast_zero,Int.sub_zero]
    exact ⟨(a.guard _).trans (b.guard _).symm,e t⟩
  | succ n ih =>
    intro t
    obtain ⟨r,s⟩ := ih t
    have g := (ih (t+1)).1
    rw [Carrier.advance,Carrier.advance,localRule,localRule,show j-1-↑n-1=j-2-↑n by omega,
      show k-1-↑n-1=k-2-↑n by omega,s,r,Bool.xor_left_inj] at g
    rw [show j-1-↑(n+1:Nat)=j-2-↑n by omega,show k-1-↑(n+1:Nat)=k-2-↑n by omega,
      show j-2-↑(n+1:Nat)=j-1-↑n-2 by omega,show k-2-↑(n+1:Nat)=k-1-↑n-2 by omega]
    exact ⟨s,g⟩

theorem SameDrive.eq (e : SameDrive x y j k) (a : Rail x p j) (b : Rail y p k)
    (m : i<j) (t : Nat) : ray x t i=ray y t (i-j+k) := by
  have r := (past a b e (j-1-i).toNat t).1
  rwa [show j-1-↑(j-1-i).toNat=i by omega,show k-1-↑(j-1-i).toNat=i-j+k by omega] at r

theorem SameDrive.order (e : SameDrive x y j k) (a : Rail x p j) (b : Rail y p k)
    (u : Slot x q i) (v : Slot y q l) (m : i<j) : j-i≤k-l := by
  obtain ⟨s,c⟩ := u
  obtain ⟨t,d⟩ := v
  have atBoth : Rail (ray x (s+t)) q i := by rw [Carrier.add];exact c.later t
  have r := atBoth.mismatch
  have g := (d.later s).before
  rw [←Carrier.add,Nat.add_comm t s] at g
  apply Classical.byContradiction
  intro lt
  have eq := g (i-j+k) (by omega)
  rw [← Carrier.add] at eq r
  rw [e.eq a b m,e.eq a b m] at r
  exact r eq

theorem SameDrive.offset (e : SameDrive x y j k) (a : Rail x p j) (b : Rail y p k)
    (u : Slot x q i) (v : Slot y q l) (m : i<j) : j-i=k-l := by
  have r := e.order a b u v m
  have f : SameDrive y x k j := fun t => (e t).symm
  exact Int.le_antisymm r (f.order b a v u (by omega))

structure Routing (x : Row) (c : Bool) : Prop where
  first : Slot x 3 8
  chosen : Slot x 6 (addr c)

theorem Routing.after {c : Bool} (h : Routing x c) (t : Nat) : Routing (ray x t) c :=
  ⟨h.first.later _,h.chosen.later _⟩

theorem Routing.different {c d : Bool} (h : Routing x c) (g : Routing y d) (r : c≠d)
    (a : Rail x p j) (b : Rail y p k) (l : (addr c:Int)<j) :
    ¬SameDrive x y j k := by
  intro e
  have sm : (8:Int)<addr c := by cases c <;> decide
  have u := e.offset a b h.first g.first (by omega)
  have v := e.offset a b h.chosen g.chosen l
  have f : addr c ≠ addr d := by cases c <;> cases d <;> first | contradiction | decide
  omega

end Rule30.CounterBranch
