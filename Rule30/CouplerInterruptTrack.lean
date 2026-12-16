import Rule30.CouplerInterruptReference

/-! Track a bit from a later row through a clipped preimage table.
One tag per entry suffices, even when the same clipped word occurs
with both tags. The hints propose ordinary one-step preimages. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
namespace Interrupt
open Ancestry

structure Strip where
  width : Nat
  count : Nat
  fixed : Nat
  base : Nat
  tails : Nat
  tags : Nat
  west : Nat
  stride : Nat
  packed : Nat

namespace Strip

def read (data stride i : Nat) := (data >>> (stride*i)) % 2^stride

def word (s : Strip) (i : Nat) :=
  s.base + (read s.tails (s.width-s.fixed) i <<< s.fixed)

def index (s r : Strip) (i z : Nat) :=
  read s.packed s.stride (4*i+z) % r.count

def image (s r : Strip) (i z : Nat) :=
  let n := read s.packed s.stride (4*i+z) / r.count
  s.west + 2*(r.word (s.index r i z) + (n <<< r.width))

def valid (s r : Strip) (remember : Bool) :=
  decide (r.width≤s.width+1 ∧ 0<r.count) &&
    (List.range s.count).all fun i => [0,1,2,3].all fun z =>
      let j := s.index r i z
      let y := s.image r i z
      correct (s.word i) s.width z y &&
      ((y >>> 1)%2^r.width == r.word j) &&
      (!remember || (s.tags.testBit i == r.tags.testBit j))

def holds (s : Strip) (x : Row) (d : Int) (remember v : Bool) :=
  ∃ i<s.count, Has x (d+1) s.width (s.word i) ∧
    (remember=true → s.tags.testBit i=v)

theorem back {s r : Strip} {x : Row} {d : Int} {remember v : Bool}
    (a : s.valid r remember=true) (h : s.holds (step x) d remember v) :
    r.holds x d remember v := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  obtain ⟨i,g,q,e⟩ := h
  obtain ⟨z,k,u⟩ := tailPair x (d+↑s.width)
  have l := a.2 i (List.mem_range.mpr g)
  rw [List.all_eq_true] at l
  have m := l z k
  dsimp only at m
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,beq_iff_eq] at m
  refine ⟨s.index r i z,Nat.mod_lt _ a.1.2,?_,?_⟩
  · intro j hj
    rw [←m.1.2,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_shiftRight,←uniquePreimage m.1.1,reconstruct q u _ (by omega)]
    congr 1
    omega
  intro b
  have f := m.2.resolve_left (by simp [b])
  exact f.symm.trans (e b)

end Strip
end Interrupt
end Rule30.Coupler
