import Rule30.TransitSpoolWire

/-!
At any prescribed distance the value received from each instruction
controls an OR into a second target. A clean channel, its two operands,
and all other scratch bits are available again for the following read.
-/
namespace Rule30.Transit.Spool

open Ruler (frame)
variable {k n d i w : Nat} {x y : Row}

theorem Effect.retain {b : Bool} (q : Effect k x y b)
    (j : Int) (l : -2-↑k≤j) (u : j< -2) : y j=x j := by
  have h := q.2.2 (-3-j).toNat (by omega)
  rwa [show (-3:Int)-↑(-3-j).toNat=j by omega] at h

theorem Clear.next {b : Bool} (h : Clear x d) (m : 2*d≤k)
    (q : Effect k x y b) : Clear y d := by
  intro j l u
  exact (q.retain j (by unfold wire at l;omega) u).trans (h j l u)

namespace Table
variable (s : Table k n)

/-- A linked operation with scratch length k cannot finish in the
first k/2 ticks. A one would still be crossing the protected region. -/
theorem enough (l : i<n) : k<2*s.wait i := by
  apply Nat.lt_of_not_ge
  intro short
  let x := fill (s.program 0 i) (fun j => decide (j= -2))
  have a : s.Ready 0 i x := fun _ g => if_neg (by omega)
  have p := (s.time_step l).2
  have r : Clear x (s.wait i) := by
    intro j _ u
    rw [show x j=decide (j= -2) from if_pos (by omega),decide_eq_false (by omega)]
  have b := (s.operation a (Nat.two_pow_pos _) l).retain (wire (s.wait i))
    (by unfold wire;omega) (by unfold wire;omega)
  rw [carried r p,r _ (Int.le_refl _) (by unfold wire;omega)] at b
  exact Bool.false_ne_true b.symm

/-- The old channel, operand and target are recovered on every
read. The target between reads is a reversible two-input update. -/
theorem remote (h : s.Ready w 0 x) (u : w<2^n) (v : Clear x d)
    (a : 0<d) (e : d%2=0) (room : 2*d+2≤k) (l : i<n) :
    let b := x (-2) ^^ (x (-1) && total w i)
    s.tick i+d+1<s.tick (i+1) ∧
    frame x (s.tick i+d) (wire d)=b ∧
    frame x (s.tick i+d) (operand d)=x (operand d) ∧
    frame x (s.tick i+d) (target d)=x (target d) ∧
    frame x (s.tick i+d+1) (target d)=(x (target d) ^^ (x (operand d) || b)) ∧
    Clear (frame x (s.tick (i+1))) d ∧
    frame x (s.tick (i+1)) (operand d)=x (operand d) ∧
    frame x (s.tick (i+1)) (target d)=x (target d) := by
  have r := s.chain h (Nat.le_of_lt l) u
  have g := s.chain h (i:=i+1) l u
  have keep (j : Int) (lo : -2-↑k≤j) (hi : j< -2) :=
    And.intro (r.retain j lo hi) (g.retain j lo hi)
  have q := keep (target d) (by unfold target wire;omega) (by unfold target wire;omega)
  have p := keep (operand d) (by unfold operand wire;omega) (by unfold operand wire;omega)
  obtain ⟨write,second,old,answer⟩ := gate (v.next (by omega) r) a e
  rw [←Ruler.add,r.2.1] at write
  rw [←Ruler.add,p.1] at second
  rw [←Ruler.add,q.1] at old
  rw [←Ruler.add,←Nat.add_assoc,q.1,p.1,r.2.1] at answer
  have time := s.enough l
  have sum := (s.time_step l).1
  exact ⟨by omega,write,second,old,answer,v.next (by omega) g,p.2,q.2⟩

end Table
end Rule30.Transit.Spool
