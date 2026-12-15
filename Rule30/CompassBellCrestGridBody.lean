import Rule30.CompassBellCrestGridPair

/-!
The clock contracts by a factor of three. A separate two-symbol
tail doubles every pass under the Thue–Morse substitution.
The counter comparison therefore occurs on a growing computation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
open Pulse (Word)

theorem growing (u : Word) : Block start start (body u) (body (grow u)) := by
  induction u with
  | nil => exact stay _
  | cons b u ih =>
    have e : Block start start (value b) (value b++value (!b)) := by
      cases b <;> unfold Block <;> decide +kernel
    rw [show grow (b::u)=b::(!b)::grow u from rfl]
    change Block _ _ _ (value b++(value (!b)++body (grow u)))
    rw [←List.append_assoc]
    exact e.append ih

def tape (h : Nat) (u : Slots) (v : Word) :=
  copies C (3^h)++pair u++copies G (3^h)++body v

theorem moves (h : Nat) (u : Slots) (v : Word) :
    Block start start (tape (h+1) u v) (tape h (half false u) (grow v)) := by
  rw [tape,tape,Nat.pow_succ']
  exact (((leading _).append (mirrored false _)).append (trailing _)).append (growing _)

theorem finalStep (u : Slots) (v : Word) (g : erase u=[]) :
    Block start start (tape 0 u v) (body (grow v)) := by
  have e := ((endClock.1.append (gone u g)).append endClock.2).append (growing v)
  simpa only [tape,Nat.pow_zero,copies,List.append_nil,List.nil_append] using e

theorem tapeLength (h : Nat) (u : Slots) (v : Word) :
    (tape h u v).length=36*(3^h+u.length+v.length) := by
  rw [tape,List.length_append,List.length_append,List.length_append,size,size,
    show C.length=12 from rfl,show G.length=24 from rfl,pairSize,bodySize]
  omega

def walk : Nat → Slots → Slots
  | 0,u => u
  | h+1,u => walk h (half false u)

theorem finish (h : Nat) (u : Slots) : erase (walk h u)=Split.walk h (erase u) := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih => rw [walk,ih,commutes,Split.walk]

theorem capBound (h m n : Nat) : 15≤cap h m n ∧ cap h m n%36=15 := by
  induction h generalizing n with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ h ih => rw [cap];specialize ih (2*n);omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid
