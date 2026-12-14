import Rule30.CompassRingTriple

/-!
A pop is one first clearance on the band four rays beyond the
physically found address. The head bit is already available.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open Pulse (Word)
open HeadPilot (q live)

def Pop (x : Row) (j t : Nat) : Prop :=
  x 2=false ∧ q.touch x (4*j) ∧ q.First x (q.clear (4*(j+1))) t

theorem pop (j : Nat) (b : Bool) (w : Word) :
    Pop (row j (b::w)) j (skip j b w) := by
  obtain ⟨a,u,e⟩ := skipped j b w
  refine ⟨empty ..,touch ..,clearance a (Nat.le_of_lt u) ?_⟩
  rw [e,launch,scale]
  exact Nat.dvd_mul_right ..

theorem noPop (j i t : Nat) : ¬Pop (row j []) i t := by
  intro h
  have := h.1
  rw [empty] at this
  contradiction

theorem unique {x : Row} {i j t u : Nat} (h : Pop x i t) (g : Pop x j u) :
    i=j ∧ t=u := by
  have e := q.unique h.2.1 g.2.1
  have : i=j := by omega
  subst i
  exact ⟨rfl,q.firstUnique h.2.2 g.2.2⟩

theorem bound {j t : Nat} {b : Bool} {w : Word} (h : Pop (row j (b::w)) j t) :
    4*j<t := by
  rw [(unique h (pop ..)).2,skip]
  have e : 4*j<scale j := Nat.lt_two_pow_self
  have u := digits b w.head?
  exact Nat.lt_of_lt_of_le e (Nat.le_mul_of_pos_right _ (by omega))

theorem afterPop (j : Nat) (b : Bool) (w : Word) :
    q.after (row j (b::w)) (skip j b w)=row (j+1) w := by
  rw [row,advance,(skipped ..).2.2,row]

theorem popClock {x : Row} {j t : Nat} (h : Pop x j t) : 0<t := h.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Ring
