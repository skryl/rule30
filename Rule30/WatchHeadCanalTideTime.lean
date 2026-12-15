import Rule30.WatchHeadCanalTidePhase

/-! The common receiver deadline is determined by total input
length. The contact time identifies the entire positive tape at
that length, including the order of all neutral prefix symbols. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch aligned)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed seed)

def height (N : Nat) := deadline N+N+3
def time (xs : Bits) (n : Nat) := (seed program).P * age xs n
def mouth (xs : Bits) (n : Nat) :=
  Sluice.port (height (size xs.length n)) (time xs n)
def travel (xs : Bits) (n : Nat) :=
  (Sluice.station (height (size xs.length n))).ticks-time xs n

variable (xs : Bits) (n : Nat)

theorem period : (seed program).P=2^28 :=
  (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program)).trans (by rfl)

theorem room (N : Nat) : Duel.budget N<(Sluice.station (height N)).ticks := by
  rw [Duel.budget,Couple.maximum,Sluice.deadline,Sluice.scale,
    show Couple.period target=(seed program).P from rfl,period,←Nat.pow_add,
    show target.width=7 from rfl]
  have h := Nat.two_pow_pos (28+(3*(deadline N+3)+3*(N+7*(deadline N+3))))
  have a := Nat.pow_le_pow_right (by decide : 0<2)
    (show 28+(3*(deadline N+3)+3*(N+7*(deadline N+3)))+1≤24*height N+65 by
      unfold height;omega)
  rw [Nat.pow_succ] at a
  omega

theorem bySize : index xs.length n≤deadline (size xs.length n) := by
  obtain ⟨i,l,g⟩ := (due (raw xs n true)).mp ⟨_,marked xs n⟩
  have e : index xs.length n≤i :=
    Nat.le_of_not_lt fun h => (path xs n _ h).2 g
  rw [length] at l
  omega

theorem exactTime : Record.stamp (raw xs n true) (index xs.length n)=time xs n := by
  rw [time,ageEq]
  rfl

theorem bound : time xs n≤Duel.budget (size xs.length n) := by
  have e := Couple.bounded target (raw xs n true) (index xs.length n)
    (deadline (size xs.length n)+3) (by have := bySize xs n;omega)
  rw [length] at e
  rw [←exactTime]
  exact e

theorem window : 0<time xs n ∧ time xs n<(Sluice.station (height (size xs.length n))).ticks := by
  refine ⟨?_,Nat.lt_of_le_of_lt (bound xs n) (room _)⟩
  have l : 0<index xs.length n := by
    unfold index Ratio.index
    omega
  have g := Focus.agedLoaded (seed program) (entry xs n true) (Focus.literal program)
  have a := Focus.Path.earlier g (w:=raw xs n true) rfl (path xs n).live l
  rw [time,ageEq]
  exact Nat.mul_pos (seed program).positive (Nat.lt_of_le_of_lt (Nat.zero_le _) a)

theorem entryLt : entry xs n true<2^(3*size xs.length n+1) := by
  have h := (Rotor.Front.Pair.Compass.Queue.range 0 (raw xs n true)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,length] at h
  have a := Nat.two_pow_pos (3*size xs.length n)
  rw [Nat.pow_succ]
  unfold entry
  omega

theorem padding : 2^(3*size xs.length n+1)∣entry xs n true+age xs n := by
  rw [arrival,rank]
  apply Nat.dvd_trans (Nat.pow_dvd_pow 2 _) (aligned _ _)
  unfold address index size Ratio.index
  omega

theorem distinct {ys : Bits} {k : Nat} (l : size xs.length n=size ys.length k)
    (e : time xs n=time ys k) : xs=ys ∧ n=k := by
  have a : age xs n=age ys k := Nat.eq_of_mul_eq_mul_left (seed program).positive e
  have u := padding xs n
  have v := padding ys k
  have h := entryLt xs n
  have g := entryLt ys k
  rw [l] at u h
  have f : entry xs n true+age xs n+entry ys k true=
      entry ys k true+age ys k+entry xs n true := by omega
  let R := 2^(3*size ys.length k+1)
  have q := congrArg (fun i => i%R) f
  dsimp only [R] at q
  rw [←Nat.mod_add_mod,←Nat.mod_add_mod (entry ys k true+age ys k),
    Nat.mod_eq_zero_of_dvd u,Nat.mod_eq_zero_of_dvd v,Nat.zero_add,Nat.zero_add,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt g] at q
  have r : raw xs n true=raw ys k true := by
    apply (Rotor.Front.Pair.Compass.Queue.Fast.comparison 0 _ _).mp
    rw [show launch 0 (raw xs n true)=launch 0 (raw ys k true) from q.symm]
  exact ⟨by rw [←recover xs n true,r,recover],by rw [←scale xs n true,r,scale]⟩

theorem uniqueSite {ys : Bits} {k : Nat} (l : size xs.length n=size ys.length k)
    (e : mouth xs n=mouth ys k) : xs=ys ∧ n=k := by
  have h := (window xs n).2
  have u := (window ys k).2
  unfold mouth Sluice.port at e
  rw [l] at e h
  exact distinct xs n l (by omega)

end Rule30.SparseTag.Tide
