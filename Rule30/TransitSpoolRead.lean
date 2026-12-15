import Rule30.TransitSpoolTable

/-!
At the selected dates the two receiver bits undergo the programmed
XOR on unaltered Rule 30 orbits. Every scratch bit returns literally.
Arbitrary lower data and clipping the program above the last light
cone are both allowed.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)
open Instruction (read decode Op)

def Effect (k : Nat) (x y : Row) (b : Bool) :=
  y (-1)=x (-1) ∧ y (-2)=(x (-2) ^^ (x (-1) && b)) ∧
    ∀ j : Nat, j<k → y (-3-↑j)=x (-3-↑j)

namespace Table

variable {k n i j w : Nat} (s : Table k n)

def source (w : Nat) := page s.m (s.p w)
def loaded (w : Nat) (z : Row) := fill (s.source w) z

theorem first (b : i≤n) (z : Row) :
    frame (s.loaded w z) (s.date i) (-1)=(!z (-1)) ∧
    frame (s.loaded w z) (s.date i) (-2)=(z (-2) ^^
        (if z (-1) then (op s.m (s.p w) (s.atIndex i)).c else total w i)) := by
  have eq : decode (s.loaded w z) (-2) (s.date i)=op s.m (s.p w) (s.atIndex i) := by
    apply decode.local
    intro j l _
    exact if_neg (by omega)
  have a := Instruction.execute (s.loaded w z) (-2) (s.date i)
  rw [eq] at a
  replace a := congrArg (fun r : Instruction.Block => (r.a,r.b)) a
  simp only [Op.act,Instruction.read,loaded,fill,if_pos (show (-2:Int)<0 by decide),
    show (-2:Int)+1= -1 by decide,if_pos (show (-1:Int)<0 by decide),
    written (s.room i b),s.data i b,Bool.xor_true,Prod.mk.injEq] at a
  exact a

theorem read (h : w<2^n) (b : i≤n) (z : Row) :
    Effect k (frame (s.loaded w z) (s.date 0))
      (frame (s.loaded w z) (s.date i)) (total w i) := by
  have a := s.first (w:=w) b z
  have u := s.first (w:=w) (Nat.zero_le _) z
  have q := pair (s.fixed i b w h)
  refine ⟨a.1.trans u.1.symm,?_,q.2 z⟩
  rw [a.2,u.2,u.1,q.1,total]
  cases z (-1) <;> simp

/-- Before date n, cells past the east end of the program are irrelevant. -/
theorem clip {x : Row} (a : ∀ j : Int, 0≤j → j<s.height → x j=s.source w j)
    (l : i≤n) (j : Int) (e : j<0) :
    frame x (s.date i) j=frame (s.loaded w x) (s.date i) j := by
  have := s.progress l (Nat.le_refl _)
  apply light_cone
  intro r _ u
  by_cases b : r<0
  · exact (if_pos b).symm
  exact (a r (by omega) (by unfold height;omega)).trans (if_neg b).symm

theorem raw {x : Row} (a : ∀ j : Int, 0≤j → j<s.height → x j=s.source w j)
    (h : w<2^n) (l : i≤n) :
    Effect k (frame x (s.date 0)) (frame x (s.date i)) (total w i) := by
  have z := s.clip a (Nat.zero_le _)
  have u := s.clip a l
  obtain ⟨b,c,d⟩ := s.read h l x
  refine ⟨?_,?_,?_⟩
  · rw [u _ (by decide),z _ (by decide),b]
  · rw [u _ (by decide),z _ (by decide),z _ (by decide),c]
  intro j f
  rw [u _ (by omega),z _ (by omega),d j f]

end Table
end Rule30.Transit.Spool
