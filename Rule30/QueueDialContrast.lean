import Rule30.QueueDialMarked
import Rule30.WatchHeadCanalNeedleReject

/-! The launch and the prepared miss are different experiments.
The long branch has a raw zero parse at the prepared date.
On the short branch erasing just the marked tap excludes every
possible marked parse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
open Compass.Pulse (Word)

variable (xs : Word)

theorem positiveAge : Binary.age 0 (input xs true)+epoch xs=
    Binary.age (count xs) (true::false::pairs (ones xs)) := by
  let c := Crossing.liveClock
  let d := { c with E:=Binary.age 0 (input xs true) }
  have h := (Binary.reaches (c:=d) (p:=program) (w:=input xs true)
    (k:=count xs) rfl (fun i l => (before xs true i l).1)).2.1
  rw [timing] at h
  have f : Flare.Focus.Path.state program (input xs true) (count xs) =
      second (generated xs) := head xs true
  rw [f] at h
  exact h

theorem length : (input xs true).length=count xs := by
  have h : (blocks xs).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih => rw [blocks,List.length_cons,List.length_cons,ih,List.length_cons];omega
  simp [input,h,last,count]

theorem negativeAge : Binary.age 0 (input xs false)+epoch xs=
    Binary.age (count xs) (false::true::pairs (ones xs)) := by
  have a : input xs false=input xs true++[false] := by simp [input,last]
  have e := positiveAge xs
  rw [a,Binary.age,Binary.appended,length,Binary.age]
  rw [Binary.age,Binary.age] at e
  rw [show Binary.body (false::true::pairs (ones xs))=
      Binary.body (true::false::pairs (ones xs))+1 by simp [Binary.body,Bool.toNat];omega,
    show Binary.body [false]=1 by rfl,Nat.mul_add 2 _ 1,Nat.mul_add (2^count xs)]
  rw [Nat.mul_add (2^count xs)] at e
  rw [Nat.mul_add (2^count xs)]
  omega

theorem laterMiss : epoch xs < Binary.elapsed program (input xs false) (count xs) := by
  have a : Flare.Focus.Path.state program (input xs false) (count xs) =
      second (false::generated xs) := head xs false
  have b : Binary.body (false::true::pairs (ones xs)) <
      Binary.body (false::generated xs) := by
    simp [generated,pairs,Binary.body,Bool.toNat]
    omega
  have c : Binary.age (count xs) (false::true::pairs (ones xs)) <
      Binary.age (count xs) (false::generated xs) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  rw [Binary.elapsed,a]
  change epoch xs < Binary.age (count xs) (false::generated xs)-_
  have f := negativeAge xs
  omega

theorem large : 8*2^count xs ≤ epoch xs := by
  have h := (Binary.bounds (input xs true)).2
  rw [length,Nat.pow_succ] at h
  have a : 13≤2*Binary.body (true::false::pairs (ones xs))+5 := by
    simp [Binary.body,Bool.toNat]
    omega
  have d := Nat.mul_le_mul_left (2^count xs) a
  have e := positiveAge xs
  rw [Binary.age,Binary.age] at e
  have p := Nat.two_pow_pos (count xs)
  omega

variable (l : 289≤xs.length)

theorem noMarkAt :
    ¬Binary.Mark (clock xs false l) [2,0] 1 ((clock xs false l).row (epoch xs)) := by
  have e : (clock xs false l).E+epoch xs=
      Binary.age (count xs) (false::true::pairs (ones xs)) := negativeAge xs
  have size (n : Nat) : (pairs n).length=2*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pairs,List.length_cons,List.length_cons,ih];omega
  have f (xs : Word) : ones xs≤xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons b xs ih =>
      rw [ones,List.length_cons]
      cases b <;> simp [Bool.toNat] <;> omega
  specialize f xs
  have p : 0 < (clock xs false l).E.log2 := by
    change 1≤(Binary.age 0 (input xs false)).log2
    rw [Binary.age,Nat.le_log2 (by omega)];omega
  have c : (false::true::pairs (ones xs)).length≤Binary.capacity (clock xs false l) 2 (count xs) := by
    rw [List.length_cons,List.length_cons,size,Binary.capacity,Nat.mul_one,count]
    omega
  rintro ⟨k,w,_,h⟩
  have g := ((Binary.parsed _ e c k _).mp h).2
  exact Bool.false_ne_true (List.cons.inj g).1.symm

theorem erased :
    let c := clock xs true l
    let x := Tower.trial (run c.x (ticks xs)) (Crossing.bank (ticks xs)+6) false
    ¬Binary.Mark c [2,0] 1 (fun i => x (i+↑(ticks xs))) := by
  let c := clock xs true l
  have e : c.E+epoch xs=Binary.age (count xs) (true::false::pairs (ones xs)) :=
    positiveAge xs
  obtain ⟨_,_,_,_,_,a,b,_⟩ := markedContact xs l
  apply Binary.noMark e
  constructor
  · change Tower.trial _ _ _ (c.tap (count xs+1)+↑(c.P*epoch xs)) ≠ _
    rw [a,Tower.trial,if_pos rfl,b]
    decide
  intro i h
  have q : c.tap (count xs+1)+↑(ticks xs)=Crossing.bank (ticks xs)+6 := a
  change Tower.trial _ _ _ (i+↑(ticks xs))=_
  rw [Tower.trial,if_neg (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
