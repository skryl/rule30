import Rule30.WatchHeadCanalSluiceSource

/-! The position of the first generated mark depends on the number
of writes. Its exact elapsed time also distinguishes every ordering
of the input flags. No placement parameter needs the last flag. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open Flare.Focus.Path (elapsed)

def address (xs : Word) := 3*index xs
def entry (xs : Word) (c : Bool) := launch 0 (raw xs c)
def rank (xs : Word) := launch (address xs) payload
def age (xs : Word) := rank xs-entry xs true
def budget (m : Nat) := 2^(24*m+55)
def gap (m : Nat) := 2^(12*m+7)
def stride (xs : Word) := 2^(12*weight xs+39)
def origin := Flare.Focus.Path.seed program
def alignment (xs : Word) :=
  origin.align (address xs+1) (rank xs-gap xs.length) (gap xs.length) (stride xs) true
def basis (xs : Word) := Flare.Focus.age origin (alignment xs)

variable (xs ys : Word)

theorem difference : entry xs true=entry xs false+gap xs.length := by
  unfold entry
  induction xs with
  | nil => decide
  | cons x xs h =>
    rw [formula,formula] at h
    rw [formula,formula,raw,raw,List.length_cons,gap,
      show 12*(xs.length+1)+7=12*xs.length+7+12 by omega,Nat.pow_add 2 _ 12]
    simp only [Queue.body,Nat.pow_zero,Nat.one_mul,show (2:Nat)^12=4096 by decide]
    unfold gap at h
    simp only [Nat.pow_zero,Nat.one_mul] at h
    omega

theorem strideEq : gap xs.length*stride xs=2^(address xs+1)*1 := by
  rw [gap,stride,←Nat.pow_add,Nat.mul_one]
  congr 1
  unfold address index
  omega

theorem entryLt : entry xs true<2^(address xs) := by
  have b := (Queue.range 0 (raw xs true)).2
  rw [Queue.limit,length] at b
  have q : 0+3*(4*xs.length+3)+1≤address xs := by unfold address index;omega
  have f := Nat.two_pow_pos (0+3*(4*xs.length+3))
  have d := Nat.pow_le_pow_right (by decide : 0<2) q
  rw [Nat.pow_succ] at d
  unfold entry
  omega

theorem window : 0<age xs ∧ age xs<budget xs.length := by
  have h := bound xs
  have r := (Queue.range (address xs) payload).2
  have q : Queue.limit (address xs) payload+1 ≤24*xs.length+55 := by
    rw [Queue.limit,show payload.length=3 from rfl]
    unfold address index
    omega
  have m := Nat.pow_le_pow_right (by decide : 0<2) q
  rw [Nat.pow_succ] at m
  have a : 2^(address xs)≤rank xs := by
    rw [rank,formula,Nat.mul_succ];omega
  have z := entryLt xs
  change rank xs≤_ at r
  unfold age budget
  omega

theorem arrival : entry xs true+age xs=rank xs := by
  have := (window xs).1
  unfold age at *
  omega

theorem ageEq : age xs=elapsed program (raw xs true) (index xs) := by
  unfold Flare.Focus.Path.elapsed Flare.Focus.Path.state
  change age xs=launch (3*index xs) (iterateSource CTS.next (start xs true) (index xs)).tape-_
  rw [(path xs).endAt]
  rfl

theorem phase (c : Bool) :
    (basis xs).row (entry xs c+age xs) ((basis xs).tap (address xs+1))=c := by
  have g := origin.pair _ (rank xs-gap xs.length) _ _ _ true (strideEq xs) (by decide)
  have a := arrival xs
  have b := difference xs
  rw [basis,Flare.Focus.aged,Flare.Focus.location]
  cases c
  · rw [show entry xs false+age xs=rank xs-gap xs.length by omega]
    exact g.1
  rw [show alignment xs+(entry xs true+age xs)=
      alignment xs+gap xs.length+(rank xs-gap xs.length) by omega]
  exact g.2

theorem ranked (l : xs.length=ys.length) (h : address xs<address ys) : age xs<age ys := by
  have g := Nat.pow_le_pow_right (by decide : 0<2)
    (show address xs+1≤address ys from h)
  have z := Nat.mul_le_mul_right (Queue.body payload+1) g
  rw [Nat.pow_succ,Nat.mul_right_comm] at z
  have u := arrival xs
  have v := arrival ys
  have t := (window xs).1
  have d : entry ys true<rank xs := by
    have b := (Queue.range 0 (raw ys true)).2
    rw [Queue.limit,length] at b
    have q : 0+3*(4*ys.length+3)+1≤address xs := by unfold address index;omega
    have f := Nat.two_pow_pos (0+3*(4*ys.length+3))
    have a := Nat.pow_le_pow_right (by decide : 0<2) q
    rw [Nat.pow_succ] at a
    rw [rank,formula,Nat.mul_succ]
    unfold entry
    omega
  unfold rank at *
  rw [formula] at u v d
  omega

theorem rawUnique (h : raw xs true=raw ys true) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [raw] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [raw] at h
    | cons y ys =>
      simp only [raw,List.cons.injEq] at h
      rw [h.1,ih _ h.2.2.2.2]

theorem distinct (l : xs.length=ys.length) (a : age xs=age ys) : xs=ys := by
  have h : address xs=address ys := by
    rcases Nat.lt_trichotomy (address xs) (address ys) with e|e|e
    · exact False.elim ((Nat.ne_of_lt (ranked xs ys l e)) a)
    · exact e
    exact False.elim ((Nat.ne_of_lt (ranked ys xs l.symm e)) a.symm)
  have q := arrival xs
  rw [rank,h,a,←show rank ys=launch (address ys) payload from rfl,←arrival ys] at q
  exact rawUnique xs ys ((Fast.comparison 0 _ _).mp
    (congrArg (fun n => n%2^Fast.precision 0 (raw ys true)) (Nat.add_right_cancel q)))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
