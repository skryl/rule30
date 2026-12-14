import Rule30.TransitRelayProgram

/-!
Read the finite program from any right half-row, with an arbitrary
left continuation. Equality after running implies equality before
running when the right tail agrees. This recovers the program cells
from the common continuation at each turn.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open Packet (evolve)

def row (w : Nat) : Row := fun j => if 0≤j then w.testBit j.toNat else false
def Panel (x : Row) (w : Nat) := ∀ i : Nat, x i=w.testBit i
def blank (x : Row) := ∀ j : Int, 22<j → x j=false
def inputs (x : Row) : Bits := ⟨x 3,x 1,x 0⟩

variable {x y : Row} {w z t : Nat} {g : Gate} {d : Bits}

theorem row.panel (w : Nat) : Panel (row w) w := by
  intro i
  simp [row]

theorem Panel.top (p : Panel x w) (small : w<2^23) : blank x := by
  intro j hi
  rw [← Int.toNat_of_nonneg (by omega : 0≤j),p]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Panel.after (p : Panel x w) (t : Nat) : Panel (frame x t) (evolve w t) := by
  intro i
  have a : Packet.Has x 0 (i+1+2*t) w := fun k _ => by rw [Int.zero_add,p]
  have h := a.after (m:=i+1) t (Nat.le_refl _) i (by omega)
  rw [Int.zero_add,Int.add_comm] at h
  exact h.symm

theorem Panel.cell (p : Panel x w) (i : Int) (h : 0≤i) :
    x i=w.testBit i.toNat := by simpa [Int.toNat_of_nonneg h] using p i.toNat

theorem Panel.before (p : Panel (frame x t) z) (endWord : evolve w t=z)
    (tail : blank x) (le : w<2^23) : Panel x w := by
  have a := row.panel w
  have q := a.after t
  rw [endWord] at q
  intro i
  rw [← a i]
  by_cases e : x i=row w i
  · exact e
  have ne : x≠row w := fun h => e (congrFun h i)
  obtain ⟨j,h⟩ := exists_rightmost (r:=22) ne (fun k gt =>
    (tail k gt).trans (a.top le k gt).symm)
  have l : 0≤j := Int.le_of_not_gt (fun lt => e (h.2 _ (by omega)))
  exact False.elim ((Ruler.front h t).1 ((p.cell _ l).trans (q.cell _ l).symm))

theorem Panel.read (p : Panel x w) :
    inputs x=⟨w.testBit 3,w.testBit 1,w.testBit 0⟩ := by
  rw [inputs,p.cell 3 (by decide),p.cell 1 (by decide),p.cell 0 (by decide)]
  rfl

def Ready (x : Row) (g : Gate) (d : Bits) := Panel x (program g d)
def Merged (x : Row) (d : Bits) := Panel x (common d)

theorem fits (g : Gate) (d : Bits) : program g d<2^23 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Ready.read (h : Ready x g d) : inputs x=d := by
  rw [Panel.read h]
  obtain ⟨u,v,t⟩ := d
  clear h
  decide +revert +kernel

theorem Merged.read (h : Merged x d) : inputs x=d := by
  rw [Panel.read h]
  obtain ⟨u,v,t⟩ := d
  clear h
  decide +revert +kernel

theorem Ready.tail (h : Ready x g d) : blank x := Panel.top h (fits g d)

theorem Ready.merge (h : Ready x g d) : Merged (frame x (delay g)) (d.mix g) := by
  have a := Panel.after h (delay g)
  rw [table] at a
  exact a

theorem Ready.of_merge (p : Merged (frame x (delay g)) (d.mix g)) (b : blank x) :
    Ready x g d := Panel.before p (table ..) b (fits ..)

theorem Merged.next (h : Merged x d) : Merged (frame x 256) d.turn := by
  have a := Panel.after h 256
  rw [feedback] at a
  exact a

theorem Ready.next (h : Ready x g d) : Ready (frame x 256) g (d.next g) := by
  apply Ready.of_merge
  · rw [← Ruler.add,Nat.add_comm,Ruler.add,Bits.follow]
    exact h.merge.next
  exact West.blank (b:=22) h.tail 256

end Rule30.Transit.Relay
