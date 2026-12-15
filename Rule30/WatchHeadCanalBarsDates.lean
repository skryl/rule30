import Rule30.WatchHeadCanalBarsSchedule

/-! A later first command has a strictly later genuine contact.
Distinct equal-weight flag words also have distinct elapsed times.
All of them produce distinct losses at the fixed oscillator. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch formula aligned limit)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
set_option maxRecDepth 4500

private theorem unique {u v : Bits} (e : digit u=digit v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> first | rfl | rw [digit,digit] at e;omega
  | cons x u ih =>
    cases v with
    | nil => rw [digit,digit] at e;omega
    | cons y v =>
      rw [digit,digit] at e
      cases x <;> cases y <;> simp [Bool.toNat] at e
      all_goals first | omega | exact congrArg (List.cons _) (ih (by omega))

private theorem early (b : Bool) (v : Bits) :
    ∃t,digit (bar b++v)=digit (List.replicate 7 false)+2^21*t := by
  have f : bar b=List.replicate 7 false++(bar b).drop 7 := by cases b <;> rfl
  rw [f,List.append_assoc,concatenate,List.length_replicate]
  exact ⟨_,rfl⟩

theorem separated {xs ys : Bits} (e : xs.length=ys.length) (h : xs≠ys) (v : Bits) :
    launch 0 (input xs v)+50000<launch 0 (input ys v) ∨
    launch 0 (input ys v)+50000<launch 0 (input xs v) := by
  have d : digit (input xs v)≠digit (input ys v) := by
    intro a
    apply h
    have f := (recover xs v).1
    rw [e,unique a,(recover ys v).1] at f
    exact f.symm
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  cases xs with
  | nil => cases ys <;> simp_all
  | cons x xs =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      simp only [input,packed,List.append_assoc] at d ⊢
      obtain ⟨a,u⟩ := early x (packed xs++v)
      obtain ⟨b,w⟩ := early y (packed ys++v)
      omega

variable (n : Nat) (xs ys : Bits) (e : xs.length=ys.length)
include e

theorem later (h : highs xs<highs ys) : epoch n xs+50000<epoch n ys := by
  let b := xs.length
  let i := addressAt n b (highs xs)
  let j := addressAt n b (highs ys)
  have l : i+42≤j := by unfold i j addressAt command;omega
  have t : 2^42*label n b (highs xs)≤label n b (highs ys) := by
    rw [label,label,formula,formula,←Nat.mul_assoc,←Nat.pow_add,Nat.add_comm 42]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) l)
  have a := arrival n xs
  have c := arrival n ys
  rw [←e] at c
  have q := (Rotor.Front.Pair.Compass.Queue.range 0 (input ys (intact n))).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,sizeInput n ys _ (.inl (.inl rfl)),←e,Nat.zero_add] at q
  have s : 2^(3*extent n b)≤label n b (highs xs) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (show 3*extent n b≤i by have := addressBound n b (highs xs);unfold i;omega))
      (Nat.le_of_dvd (Rotor.Front.Pair.Compass.Queue.range _ _).1 (aligned _ _))
  have := Nat.two_pow_pos (3*extent n b)
  unfold b at *
  omega

theorem apart (h : xs≠ys) :
    epoch n xs+50000<epoch n ys ∨ epoch n ys+50000<epoch n xs := by
  rcases Nat.lt_trichotomy (highs xs) (highs ys) with l|g|l
  · exact .inl (later n xs ys e l)
  · have a := arrival n xs
    rw [e,g] at a
    have c := arrival n ys
    have := separated e h (intact n)
    omega
  exact .inr (later n ys xs e.symm l)

theorem order (h : epoch n xs+50000<epoch n ys) :
    contact n xs<contact n ys ∧ stamp n ys<stamp n xs := by
  have i := smallAdjust n xs
  have j := smallAdjust n ys
  have u := corrected n xs
  have v := corrected n ys
  have g := room n ys
  have a := lossTime n xs
  have c := lossTime n ys
  rw [←e] at g
  rw [tempo,Cable.Duplex.T,Cable.Oscillator.delay,K] at a c
  rw [←e] at c
  simp only [prepared,contact,shift,Tide.period] at u v g a c ⊢
  omega

theorem distinct (h : xs≠ys) :
    contact n xs≠contact n ys ∧ stamp n xs≠stamp n ys := by
  rcases apart n xs ys e h with l|l
  · have := order n xs ys e l;omega
  have := order n ys xs e.symm l;omega

theorem dates (h : highs xs<highs ys) :
    indexAt n xs<indexAt n ys ∧ contact n xs<contact n ys ∧ stamp n ys<stamp n xs := by
  refine ⟨?_,order n xs ys e (later n xs ys e h)⟩
  rw [indexAt,indexAt,e,command,command];omega

end Rule30.SparseTag.Square.Bars
