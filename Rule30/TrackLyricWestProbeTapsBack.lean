import Rule30.TrackLyricWestProbeTapsWind

/-! The returning sweep skips the sentinel. It records a single
end mark on encountering the highest remaining one. At the head
mark, a three-bit shift register supplies the instruction data. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

abbrev Card (p : CTS.Program) := Fin p.size × Bool

structure Back (p : CTS.Program) where
  one : Bool
  two : Bool
  three : Bool
  found : Bool
  card : Option (Card p)

variable {p : CTS.Program} {s m i n : Nat}

def returning (p : CTS.Program) : Back p := ⟨false,false,false,false,none⟩
def turn (z : Token p) (u : Back p) : Back p × Pair :=
  let c := if z.mark then some (z.instruction,symbol u.one u.two u.three) else u.card
  (⟨z.bit,u.one,u.two,z.bit || u.found,c⟩,(z.mark,z.bit && !u.found))

def back (p : CTS.Program) (s i : Nat) : Nat → Back p
  | 0 => returning p
  | n+1 => (turn (token p s i) (back p s (i+1) n)).1
def signs (p : CTS.Program) (s m i : Nat) :=
  (turn (token p s i) (back p s (i+1) (m-(i+1)))).2

theorem state (p : CTS.Program) (s i n : Nat) :
    let u := back p s i (n+3)
    u.one=field s i ∧ u.two=field s (i+1) ∧ u.three=field s (i+2) := by
  dsimp only
  rw [back,back,back,tokenAt,tokenAt,tokenAt]
  exact ⟨rfl,rfl,rfl⟩

variable (y : Visit p s m)

def Visit.card := (Queue.phase p (3*y.k),y.a)

theorem tokenMark (i : Nat) :
    (token p s i).mark=true ↔ i=y.head := by rw [tokenAt];exact uniqueHead y i

theorem firstCard (l : y.head+n=m) :
    (back p s y.head n).card=some y.card := by
  have d := spacing y
  obtain ⟨q,g⟩ := Nat.exists_eq_add_of_le (show 4≤n by omega)
  rw [show n=q+3+1 by omega,back,turn,if_pos ((tokenMark y _).mpr rfl)]
  obtain ⟨x,u,a⟩ := state p s (y.head+1) q
  rw [x,u,a,headBit y,tokenAt,Visit.card]
  change some (phaseAt (indexAt p (_+3*y.k)),_)=_
  rw [instruction]

theorem instructionAt (l : i≤y.head) (g : i+n=m) :
    (back p s i n).card=some y.card := by
  induction n generalizing i with
  | zero => have := spacing y;omega
  | succ n ih =>
    by_cases e : i=y.head
    · subst i;exact firstCard y g
    rw [back,turn,if_neg (mt (tokenMark y i).mp e)]
    exact ih (by omega) (by omega)

theorem request : (back p s 0 m).card=some y.card :=
  instructionAt y (Nat.zero_le _) (Nat.zero_add _)

theorem crossed (e : i+n=m) : (back p s i n).found=true ↔ i≤y.last := by
  induction n generalizing i with
  | zero =>
    have g := spacing y
    simp [back,returning]
    omega
  | succ n ih =>
    rw [back,turn,tokenAt]
    dsimp only
    rw [Bool.or_eq_true,ih (by omega)]
    by_cases h : i=y.last
    · subst i;rw [topDigit y];simp
    by_cases k : y.last<i
    · rw [aboveTop y k (by omega)];simp;omega
    omega

theorem landmarks (l : i<m) :
    signs p s m i=(decide (i=y.head),decide (i=y.last)) := by
  rw [signs,turn,tokenAt]
  dsimp only
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [uniqueHead y,decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    crossed y (by omega),decide_eq_true_eq]
  by_cases h : i=y.last
  · rw [h,topDigit y];simp
  by_cases k : y.last<i
  · rw [aboveTop y k l];simp;omega
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
