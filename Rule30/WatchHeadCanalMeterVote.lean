import Rule30.WatchHeadCanalMeterResult

/-! A three-cell control word. The receiver runs two whole laps
before its third append reads the majority decision. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
open Packet Plan.Packed

def input (a b c : Bool) : Nat :=
  0x112015b3 + 2^25 * (a.toNat + 2*b.toNat + 4*c.toNat)

def code (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

def Data (x : Row) (a b c : Bool) :=
  Lower x 0 12 ∧ Has x 1 63 (input a b c)

/-- Only the eastern causal cone shrinks. The known clock supplies the
western neighbor, provided no 01 has hit the boundary. -/
def line (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => evolve (join 1 1 (clock (12+i)).toNat (line z i)) 1

def lastWord (a b c : Bool) := line (input a b c) 52 % 2048

theorem pins (a b c : Bool) :
    (input a b c).testBit 25=a ∧ (input a b c).testBit 26=b ∧
    (input a b c).testBit 27=c := by decide +revert +kernel

theorem outside (a b c : Bool) (k : Fin 63) (l : k.val < 25 ∨ 27 < k.val) :
    (input a b c).testBit k.val=(input false false false).testBit k.val := by
  decide +revert +kernel

set_option maxRecDepth 6000
set_option maxHeartbeats 9000000

theorem untouched (a b c : Bool) (i : Fin 52) :
    clock (12+i.val)=true ∨ (line (input a b c) i.val).testBit 0=false := by
  decide +revert +kernel

theorem warm (a b c : Bool) (i : Fin 2) :
    (line (input a b c) (26*i.val)).testBit 4=true := by
  decide +revert +kernel

theorem corrected (a b c : Bool) :
    if code a b c then lastWord a b c=0x523
    else lastWord a b c=0x153 ∨ lastWord a b c=0x3d3 := by
  decide +revert +kernel

theorem one (d : Bool) :
    code d d d=d ∧ code (!d) d d=d ∧ code d (!d) d=d ∧ code d d (!d)=d := by
  decide +revert +kernel

variable {x : Row} {a b c : Bool} {j : Nat}

theorem Data.frame (h : Data x a b c) (l : j≤52) :
    Lower (run x j) 0 (12+j) ∧ Has (run x j) 1 (63-j) (line (input a b c) j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨g,f⟩ := ih (by omega)
    have q : ¬hit (run x j) 0 := by
      rintro ⟨m,n⟩
      have u := untouched a b c ⟨j,by omega⟩
      change clock (12+j)=true ∨ (line (input a b c) j).testBit 0=false at u
      rw [←g.current,f 0 (by omega),m] at u
      exact Bool.noConfusion (n.symm.trans (u.resolve_left (by decide)))
    refine ⟨g.next q,?_⟩
    have u : Has (run x j) 0 1 (clock (12+j)).toNat := by
      intro i v
      rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,g.current]
      cases clock (12+j) <;> decide
    exact (u.append f).after 1 (by omega)

theorem Data.finish (h : Data x a b c) :
    Lower (run x 52) 0 12 ∧ Has (run x 52) 1 11 (lastWord a b c) := by
  obtain ⟨g,f⟩ := h.frame (j:=52) (by decide)
  refine ⟨g.phase (by decide),fun i l => ?_⟩
  rw [lastWord,show 2048=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact f i l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Vote
