import Rule30.CompassBellCrestTempoFieldCarryChoralGrow

/-! An endpoint certificate suffices for every earlier tick. The
frontier includes one unit of credit if a disjunction is known. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


def Line.edge (u : Line) := u.size+u.flag.toNat

theorem edge (u : Line) : u.next.edge≤max 2 (u.edge-1) := by
  rw [Line.next,Line.edge,Line.edge]
  split <;> cases u.flag
  all_goals simp only [Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Bool.toNat_false]
  all_goals have := Bool.toNat_le (u.bits.testBit (u.size-2))
  all_goals try simp only [Bool.true_or,Bool.false_or,Bool.toNat_true]
  all_goals omega

theorem back (u : Line) (n : Nat) : (sweep u n).edge≤max 2 (u.edge-n) := by
  induction n with
  | zero => rw [sweep];omega
  | succ n ih =>
    change (sweep u n).next.edge≤_
    have := edge (sweep u n)
    omega

theorem reach (u : Line) (n i : Nat) (h : i≤n) :
    (sweep u n).edge≤max 2 ((sweep u i).edge-(n-i)) := by
  induction n with
  | zero => rw [show i=0 by omega];omega
  | succ n ih =>
    by_cases l : i≤n
    · have p := ih l
      change (sweep u n).next.edge≤_
      have := edge (sweep u n)
      omega
    rw [show i=n+1 by omega];omega

theorem sweepAdd (u : Line) (n m : Nat) : sweep u (n+m)=sweep (sweep u n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,sweep,ih,sweep]

theorem restore (u : Line) (n : Nat) : waves u n=sweep u (20*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,waves,ih,sweepAdd]

theorem spans (a b : Bool) (i : Nat) (h : i≤8920) :
    9833<i+(sweep (prep a b) i).size := by
  have p := (enough a b).2
  rw [restore] at p
  have e := reach (prep a b) 8920 i h
  have q := Bool.toNat_le (sweep (prep a b) i).flag
  unfold Line.edge at *
  rw [show (20:Nat)*446=8920 by rfl] at p
  omega

theorem stays {x : Row} {j : Int} {a b : Bool} (h : Has x j (prep a b)) (t : Nat)
    (g : t≤8920) : Has (run x t) (j+↑t) (sweep (prep a b) t) := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.add_zero];exact h
  | succ t ih =>
    have p := spans a b t (by omega)
    rw [run,show j+↑(t+1)=j+↑t+1 by omega]
    exact (ih (by omega)).next (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
