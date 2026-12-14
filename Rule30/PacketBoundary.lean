import Rule30.PacketTail

/-!
The last mismatch with the periodic tail is a geometric boundary,
independent of which period one tests. Its two possible phases read
the current register without looking at the contents of the prefix.
-/
namespace Rule30.Diagonal.Packets
open GrowingWord (one two three)
open Sections (drop)
open Forward (act)

def Cycle (w : Stream) (m : Nat) := 0 < m ∧ ∀ i, w (i+m) = w i

def front (n : Nat) (x : Bool) := if x then n-4 else n

/-- At positions strictly beyond j the period p works, and exactly
at j it fails. -/
structure Last (u : Tape) (p j : Nat) : Prop where
  pos : 0 < p
  hit : u j ≠ u (j+p)
  past : ∀ i > j, u i = u (i+p)

/-- The suffix starting at j+1 is periodic. No suffix containing j
can be periodic for any positive period. -/
structure Boundary (u : Tape) (j : Nat) : Prop where
  periodic : ∃ p > 0, ∀ i > j, u i = u (i+p)
  minimal : ∀ q > 0, ¬ ∀ i ≥ j, u i = u (i+q)

variable {u : Tape} {n m k : Nat} {x : Bool} {w : Stream}

theorem Last.boundary {p j : Nat} (h : Last u p j) : Boundary u j := by
  refine ⟨⟨p,h.pos,h.past⟩,?_⟩
  intro q pos e
  exact h.hit ((e j (by omega)).trans ((h.past (j+q) (by omega)).trans
    (by rw [show j+q+p=j+p+q by omega,← e (j+p) (by omega)])))

theorem Boundary.unique {j l : Nat} (a : Boundary u j) (b : Boundary u l) : j=l := by
  by_cases h : j=l
  · exact h
  obtain ⟨p,hp,e⟩ := a.periodic
  obtain ⟨q,hq,f⟩ := b.periodic
  by_cases lt : j<l
  · exact False.elim (b.minimal p hp (fun i hi => e i (by omega)))
  · exact False.elim (a.minimal q hq (fun i hi => f i (by omega)))

theorem Cycle.shifted (c : Cycle w m) (k : Nat) : Cycle (shift w k) m := by
  refine ⟨c.1,?_⟩
  intro i
  rw [shift,shift,show i+m+k=i+k+m by omega,c.2]

theorem Cycle.tape (c : Cycle w m) (i : Nat) :
    stream w (i+228*m) = stream w i := by
  rw [stream,stream,show (i+228*m)/228=i/228+m by omega,
      show (i+228*m)%228=i%228 by omega,c.2]

theorem Frame.past (h : Frame u n x w) (c : Cycle w m) (i : Nat) (hi : n < i) :
    u i = u (i+228*m) := by
  let j := i-n
  have a := congrFun h.data j
  have b := congrFun h.data (j+228*m)
  rw [drop,marked,if_neg (by unfold j;omega),show n+j=i by unfold j;omega] at a
  rw [drop,marked,if_neg (by unfold j;omega),← Nat.add_assoc,
      show n+j=i by unfold j;omega,c.tape] at b
  exact a.trans b.symm

theorem Frame.future (h : Frame u n x w) (pos : 0 < m) :
    u (n+228*m) = three := by
  have a := congrFun h.data (228*m)
  rw [drop,marked,if_neg (by omega),stream,show (228*m)%228=0 by omega,(commands _).1] at a
  exact a

theorem Frame.behind (h : Frame u n x w) (pos : 0 < m) (long : 4 ≤ n)
    {i : Nat} (lt : i < 4) :
    u (n-4+i+228*m) = if i=0 then two else trail true i := by
  let d := 228*(m-1)+224+i
  have a := congrFun h.data d
  rw [drop,marked,if_neg (by unfold d;omega),stream,show n+d=n-4+i+228*m by unfold d;omega,
      show d%228=224+i by unfold d;omega] at a
  exact a.trans (baseline _ ⟨i,lt⟩)

theorem Frame.last (h : Frame u n x w) (s : Shape u n x) (c : Cycle w m) :
    Last u (228*m) (front n x) := by
  have pos := c.1
  have long := s.long
  cases x with
  | false =>
    refine ⟨by omega,?_,h.past c⟩
    change u n ≠ _
    rw [show front n false = n from rfl,h.here,h.future pos]
    decide
  | true =>
    change Last u (228*m) (n-4)
    constructor
    · omega
    · have e := h.behind pos long (i:=0) (by decide)
      rw [Nat.add_zero] at e
      have a := s.tail 0 (by decide)
      rw [Nat.add_zero] at a
      rw [e,a]
      decide
    intro i hi
    by_cases after : n < i
    · exact h.past c i after
    by_cases eq : i=n
    · rw [eq,h.here,h.future pos];rfl
    let j := i-(n-4)
    have lt : j<4 := by unfold j;omega
    rw [show i=n-4+j by unfold j;omega,s.tail j lt,h.behind pos long lt,
        if_neg (by unfold j;omega)]

/-- The active cut has reached the cyclic part of the program.
The earlier commands can be arbitrary. -/
theorem boundary (pos : 0<k) (c : Cycle (shift w k) m) (s : Bool) :
    Boundary (powers (input s w) (84*k)) (front (cut k) (track w s k)) :=
  ((factor s w k).last (shape s w pos) c).boundary

/-- The same statement on the one underlying Rule 30 spacetime. -/
theorem physical_boundary (pos : 0<k) (c : Cycle (shift w k) m) (s : Bool) :
    Boundary (pairAt (seed s w) (84*k)) (front (cut k) (track w s k)) := by
  rw [physical]
  exact boundary pos c s

end Rule30.Diagonal.Packets
