import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStore

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At two ordinary forward ticks each hidden write costs one bare, unsigned input site.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

variable {r : Tape} {c d : Bool}

def block (b : Bool) := assemble (write b)

theorem widthBlock (b : Bool) : Prefix (block b) 124 := by
  rw [←sizeWrite b];exact append (write b)

private theorem far (g : ∀j,k≤j → x j=r j) (t : Nat) :
    ∀j,k+2*t≤j → steps x t j=steps r t j := by
  induction t with
  | zero => exact g
  | succ t ih =>
    intro j l
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2 z,steps,steps,push,push,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem startEqual (c d : Bool) (s : Tape) (i : Nat) (l : i<4) :
    block c s i=block d s i := by
  have q (b : Bool) : block b s i=(Field.raw true).testBit i := by
    cases b <;> exact if_pos (by omega : i<20)
  rw [q,q]

private theorem endEqual (c d : Bool) (s : Tape) (i : Nat) (l : 54≤i) :
    block c s i=block d s i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have q (b : Bool) : drop (block b s) 54=assemble [.a,.a,.a,.a,.a] s := by
    cases b
    · exact (append [.b,.a,.b]).endAt _
    · exact (append [.b,.pin false]).endAt _
  exact congrFun ((q c).trans (q d).symm) j

private theorem aligned (c d : Bool) (i : Fin 58) :
    steps (block c empty) 2 i.val=
      if i.val=27 then c else steps (block d empty) 2 i.val := by
  decide +revert +kernel

theorem switch (p : Prefix w n) (c d : Bool) (s : Tape) :
    steps (w (block c s)) 2=RingScan.replace (steps (w (block d s)) 2) (n+27) c := by
  funext j
  rw [RingScan.replace]
  by_cases l : j<n+4
  · rw [if_neg (by omega)]
    refine Machine.Fixed.tickSame ?_ _ _ l
    intro i h
    by_cases a : i<n
    · exact p.same _ _ _ a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
    change drop (w (block c s)) n i=drop (w (block d s)) n i
    rw [p.endAt,p.endAt]
    exact startEqual _ _ _ _ (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  by_cases h : i<58
  · have q (b : Bool) : Window (w (block b s)) n 124 (block b empty) := by
      intro z t
      change drop (w (block b s)) n z=_
      rw [p.endAt]
      exact (widthBlock b).same _ _ _ t
    simp only [Nat.add_left_cancel_iff]
    rw [Boundary.cone (q c) 2 _ (by omega) (by omega),
      Boundary.cone (q d) 2 _ (by omega) (by omega)]
    exact aligned c d ⟨i,h⟩
  rw [if_neg (by omega)]
  apply far (k:=n+54) _ 2 _ (by omega)
  intro j t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  change drop (w (block c s)) n j=drop (w (block d s)) n j
  rw [p.endAt,p.endAt]
  exact endEqual _ _ _ _ (by omega)

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
