import Rule30.CompassFourRecord

/-!
Three successive raw taps. Over five returns the first always
flips. The second flips for one value of the first read. The
third changes for exactly one or exactly three of the four
possible pairs of reads. This is a two-control conjunction up
to fixed choices of polarity. Either view of the record works.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan

def change (i n k : Nat) :=
  parallel.signal i n k ^^ parallel.signal i (n+5) k

theorem change.periodic (i n k : Nat) : change i (n%2^k) k=change i n k := by
  have step (a : Nat) : change i (a+2^k) k=change i a k := by
    rw [change,change,Nat.add_right_comm a (2^k) 5,
      parallel.flip,parallel.flip]
    simp
  have loop (m : Nat) : change i (n%2^k+2^k*m) k=change i (n%2^k) k := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,step,ih]
  have h := loop (n/2^k)
  rwa [Nat.mod_add_div,eq_comm] at h

theorem change.first (i n : Nat) : change i n 0=true := by
  rw [← change.periodic,show n%2^0=0 by omega,change]
  have e := parallel.periodic i 5 1 0 (by decide)
  change parallel.signal i 5 0=parallel.signal i 1 0 at e
  have f : parallel.signal i 1 0=(!parallel.signal i 0 0) := parallel.flip i 0 0
  rw [Nat.zero_add,e,f]
  simp

def trigger (i : Nat) := if change i 0 1 then 0 else 1

theorem trigger.lt (i : Nat) : trigger i<2 := by
  unfold trigger
  split <;> decide

theorem change.second (i n : Nat) : change i n 1=decide (n%2=trigger i) := by
  have h : change i 1 1=(!change i 0 1) := by
    have a : parallel.signal i 5 1=parallel.signal i 1 1 := parallel.periodic i 5 2 1 (by decide)
    have b : parallel.signal i 6 1=parallel.signal i 2 1 := parallel.periodic i 6 2 1 (by decide)
    have c : parallel.signal i 2 1=(!parallel.signal i 0 1) := parallel.flip i 0 1
    rw [change,change,Nat.zero_add,show 1+5=6 by decide,a,b,c]
    exact (show ∀ a b : Bool, (b ^^ !a)=(!(a ^^ b)) by decide) _ _
  rw [← change.periodic,show 2^1=2 by decide]
  have alt : n%2=0 ∨ n%2=1 := by omega
  cases g : change i 0 1 <;> rcases alt with e|e <;> rw [e] <;> simp [h,trigger,g]

structure Setting where
  inverted : Bool
  slot : Nat

def Setting.fires (s : Setting) (k : Nat) := s.inverted ^^ decide (k=s.slot)

def choose (a b c : Bool) : Setting :=
  let sign := if a=b then a else c
  ⟨sign,if a≠sign then 0 else if b≠sign then 1 else if c≠sign then 2 else 3⟩

private theorem choose.correct (a b c d : Bool) :
    let s := choose (a ^^ !b) (b ^^ !c) (c ^^ !d)
    s.slot<4 ∧ s.fires 0=(a ^^ !b) ∧ s.fires 1=(b ^^ !c) ∧
      s.fires 2=(c ^^ !d) ∧ s.fires 3=(d ^^ a) := by
  decide +revert +kernel

def setting (i : Nat) := choose (change i 0 2) (change i 1 2) (change i 2 2)

theorem setting.correct (i : Nat) :
    let s := setting i
    s.slot<4 ∧ s.fires 0=change i 0 2 ∧ s.fires 1=change i 1 2 ∧
      s.fires 2=change i 2 2 ∧ s.fires 3=change i 3 2 := by
  have next (n : Nat) : parallel.signal i (n+5) 2=(!parallel.signal i (n+1) 2) :=
    parallel.flip i (n+1) 2
  have d : parallel.signal i 4 2=(!parallel.signal i 0 2) := parallel.flip i 0 2
  have a := next 0
  have b := next 1
  have c := next 2
  have e := next 3
  dsimp only [setting,change]
  rw [a,b,c,e,show 3+1=4 by decide,d,Bool.not_not]
  exact choose.correct _ _ _ _

theorem change.third (i n : Nat) : change i n 2=(setting i).fires (n%4) := by
  obtain ⟨_,a,b,c,d⟩ := setting.correct i
  rw [← change.periodic,show 2^2=4 by decide]
  have alt : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases alt with e|e|e|e <;> rw [e] <;> exact (by first | exact a.symm | exact b.symm | exact c.symm | exact d.symm)

theorem View.one (v : View) (i n r : Nat) (h : r<2) :
    (v.signal i n 0 == v.signal i r 0)=decide (n%2=r) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro q
    have a := v.unique i 1 n r (by intro j hj;rw [show j=0 by omega,q])
    rwa [show 2^1=2 by decide,Nat.mod_eq_of_lt h] at a
  intro q
  rw [v.periodic i n 1 0 (by decide),show 2^1=2 by decide,q]

theorem View.two (v : View) (i n r : Nat) (h : r<4) :
    ((v.signal i n 0 == v.signal i r 0) && (v.signal i n 1 == v.signal i r 1))=
      decide (n%4=r) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    have c := v.unique i 2 n r (by
      intro j hj
      have e : j=0 ∨ j=1 := by omega
      rcases e with e|e <;> rw [e] <;> assumption)
    rwa [show 2^2=4 by decide,Nat.mod_eq_of_lt h] at c
  intro q
  rw [v.periodic i n 2 0 (by decide),v.periodic i n 2 1 (by decide),show 2^2=4 by decide,q]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
