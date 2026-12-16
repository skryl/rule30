import Rule30.CompassGrowthCounterRacePairTagShiftResult

/-!
Read the whole queue from one row. The stationary pulse selects
one of two fixed periodic strings. Scan east to the first
discrepancy, then scan a bounded distance west. No command
number, input, elapsed time or previous tape enters the scan.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan
open Queue.Flare (bit)

def seek (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | r+1 => match seek p r with
    | some u => some u
    | none => if p r then some r else none

def ref (q : Nat) : Row := fun j => bit (12+39*(if q=1 then 9 else 10)+j)

def east (z : Row) (i : Nat) := z (11+↑i) != ref (pulse z) (11+↑i)
def west (z : Row) (i : Nat) := z (-↑i) != ref (pulse z) (-↑i)

def mass (q i : Nat) := (11+i-(if q=1 then 3 else 8))/11
def reach (a : Nat) := 22*(a+1)
def markAt (i : Nat) := (9+i)/11

def group (a : Nat) : Option Nat → Tape
  | none => full a
  | some u => pairs (markAt u) (turn (a-markAt u))

def display (q : Nat) (b : Bool) (a : Nat) (m : Option Nat) :=
  if q=1 then if b then group a m else turn a
  else if b then full a else false::group a m

def decode (z : Row) (r : Nat) : Option Tape :=
  (seek (east z) r).map fun i =>
    let a := mass (pulse z) i
    display (pulse z) (read z) a (seek (west z) (reach a))

def Reads (z : Row) (w : Tape) :=
  (∃r,decode z r=some w) ∧ ∀r,decode z r=none ∨ decode z r=some w

variable {p : Nat → Bool} {r u v : Nat} {z : Row} {w : Tape}

theorem empty (a : ∀i<r,p i=false) : seek p r=none := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [seek,ih (fun _ h => a _ (by omega))]
    simp [a _ (Nat.lt_succ_self r)]

theorem stays (a : seek p r=some u) (b : r≤v) : seek p v=some u := by
  induction b with
  | refl => exact a
  | step _ ih => rw [seek,ih]

theorem found (a : ∀i<u,p i=false) (b : p u=true) (l : u<r) :
    seek p r=some u := by
  apply stays (r:=u+1) _ l
  rw [seek,empty a];simp [b]

theorem previous (b : p v=true) :
    ∃i,i≤v ∧ p i=true ∧ seek p (v+1)=some i := by
  have e (m : Nat) : (∀i<m,p i=false) ∨ ∃i,i<m ∧ p i=true ∧ seek p m=some i := by
    induction m with
    | zero => exact .inl (fun _ l => False.elim (by omega))
    | succ m ih =>
      rcases ih with a|⟨i,l,h,g⟩
      · cases f : p m with
        | true => exact .inr ⟨m,by omega,f,found a f (by omega)⟩
        | false =>
          left
          intro i l
          by_cases d : i=m
          · rw [d,f]
          exact a _ (by omega)
      exact .inr ⟨i,by omega,h,stays g (by omega)⟩
  rcases e (v+1) with a|⟨i,l,h,g⟩
  · rw [a v (by omega)] at b;contradiction
  exact ⟨i,by omega,h,g⟩

theorem read_of (a : decode z r=some w) : Reads z w := by
  refine ⟨⟨r,a⟩,fun m => ?_⟩
  unfold decode at a ⊢
  cases h : seek (east z) m with
  | none => exact .inl rfl
  | some i =>
    right
    cases e : seek (east z) r with
    | none => rw [e] at a;contradiction
    | some j =>
      have f : i=j := by
        rcases Nat.le_total m r with l|l
        · exact Option.some.inj ((stays h l).symm.trans e)
        exact Option.some.inj (h.symm.trans (stays e l))
      rw [f,←e]
      exact a

theorem unique {v : Tape} (a : Reads z w) (b : Reads z v) : w=v := by
  obtain ⟨r,e⟩ := a.1
  rcases b.2 r with h|h
  · rw [e] at h;contradiction
  exact Option.some.inj (e.symm.trans h)

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
