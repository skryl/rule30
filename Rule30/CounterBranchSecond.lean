import Rule30.CounterBranchWitness

/-!
The selector controls two distinct storage positions in succession.
Both possible phases after the first displacement lead to the same
second displacement. Neither requires a preset bit in the suffix.
-/
namespace Rule30.CounterBranch
open Carrier (ray Agree)
open Transit.Wake

variable {x : Row} {c a b : Bool} {t : Nat}

def firstDelay (c : Bool) := 6*((addr c:Int)-1-64).toNat

def secondDelay (c : Bool) := firstDelay c + 12*((next c:Int)-1-addr c).toNat

theorem throughFirst (eq : Agree 64 x (row (route c))) :
    Agree (addr c-1:Int) (ray x (firstDelay c)) (row (route c)) := by
  have h := branch c
  have lt := h.lt
  have g := h.copies (y:=x) (fun _ l => (eq _ l).symm) ((addr c:Int)-1-64).toNat (by omega)
  rw [show (64:Int)+↑((addr c:Int)-1-64).toNat=addr c-1 by omega] at g
  intro k lk
  exact (g k lk).symm.trans (h.rail.before.multiple _ _ lk)

theorem throughSecond (eq : Agree 64 x (row (route c))) :
    Rail (ray x (secondDelay c)) 12 (next c) := by
  let y := ray x (firstDelay c)
  let b := y (addr c)
  have g : Agree (addr c) (row (witness c b)) y := by
    intro k l
    by_cases u : k≤(addr c:Int)-1
    · exact (extension c b k u).symm.trans (throughFirst eq k u).symm
    rw [show k=addr c by omega,setting]
  rw [secondDelay,Carrier.add]
  exact (secondPath c b).forces g

theorem controlled (h : Agree 63 (ray x t) (ray (input a b) 2))
    (v : ray x t 64=c) :
    Slot x 3 8 ∧ Slot x 6 (addr c) ∧ Slot x 12 (next c) := by
  have e := steer h v
  obtain ⟨r,s⟩ := select e
  exact ⟨r,s,t+4+secondDelay c,by rw [Carrier.add];exact throughSecond e⟩

theorem second (a b : Bool) :
    Slot (input a b) 12 (next (a && b)) :=
  (controlled (a:=a) (b:=b) (fun _ _ => rfl) (gate a b)).2.2

theorem secondChanged (a b : Bool) :
    Slot (Channel.flipAt (ray (input a b) 2) 64) 12 (next (!(a && b))) := by
  have u : Agree 63 (ray (Channel.flipAt (ray (input a b) 2) 64) 0) (ray (input a b) 2) := by
    intro i l
    simp [start,Channel.flipAt,show i≠64 by omega]
  exact (controlled (c:=!(a && b)) u (by simp [start,Channel.flipAt,gate])).2.2

end Rule30.CounterBranch
