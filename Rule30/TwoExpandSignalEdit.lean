import Rule30.TwoExpandSignalSeed

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

open Center.Reverse Center.Cycle

def change (x : Row) : Row := fun i => if i= -3 then !(x i) else x i

theorem switch (h : Live x 0 b ((cmd .flip).load y)) :
    x (-3)=true ∧ Live (change x) 0 b ((cmd .set).load y) := by
  have v : x (-3)=true := h.left 3
  refine ⟨v,?_,?_⟩
  · intro i
    rw [change]
    by_cases e : i=3
    · subst i
      rw [show (0:Int)-↑(3:Nat)= -3 by decide,v]
      rfl
    rw [if_neg (by omega : (0:Int)-i≠ -3),h.left]
    exact Reflect.single true (route y 15 0) i e
  have e : Center.Reverse.word (change x) 1 13=Center.Reverse.word x 1 13 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<13
    · rw [Center.word_bit _ _ l,Center.word_bit _ _ l,change,if_neg (by omega : (1:Int)+i≠ -3)]
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt l)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) a)]
  unfold In Member
  rw [Int.zero_add,e]
  exact h.data

theorem advanced (f : Nat → Bool) (n : Nat) (r : Scripted)
    (h : Live x 0 true (preload (strip f n r))) :
    Live (run x (177*n)) 0 (value f n) (preload r) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [strip] at h
    have v := ih _ h
    rw [preload] at v
    have u := v.next
    rw [←run_add,test_eq,show (cmd (test (f n))).ticks=177 by cases f n <;> rfl] at u
    rw [Nat.mul_succ,value]
    exact u

/-- The penultimate or last command can be changed at site −3.
The chosen intervention reverses the physical bit entering the same two dates. -/
theorem redirect (f : Nat → Bool) (n k : Nat)
    (h : Live x 0 true (preload (program f n k))) :
    ∃ j, (j=n ∨ j+1=n) ∧ run x (177*j) (-3)=true ∧
      Live (change (run x (177*j))) 0 true (preload (.set :: copies .flip (n-j) (duet k))) ∧
      Live (run (change (run x (177*j))) (177*(n+1-j))) 0 (value f n) (preload (duet k)) := by
  cases a : value f n with
  | true =>
    have e := advanced f n (.flip::duet k) h
    rw [a,preload] at e
    have u := switch e
    refine ⟨n,Or.inl rfl,u.1,?_,?_⟩
    · rw [Nat.sub_self];exact u.2
    rw [show n+1-n=1 by omega]
    exact u.2.next
  | false =>
    cases n with
    | zero => contradiction
    | succ n =>
      have u : f n=true ∧ value f n=true := by
        rw [value] at a
        simpa using a
      rw [program,strip,u.1,show test true=.flip from rfl] at h
      have e := advanced f n (.flip::.flip::duet k) h
      rw [u.2,preload] at e
      have g := switch e
      refine ⟨n,Or.inr rfl,g.1,?_,?_⟩
      · rw [show n+1-n=1 by omega];exact g.2
      rw [show 177*(n+1+1-n)=177+177 by omega,run_add]
      exact (Live.next (c:=cmd .flip) (y:=preload (duet k)) g.2.next)

theorem earlier {i j : Nat} (p : j=n ∨ j+1=n)
    (u : Live x 0 true (preload (.set :: copies .flip (n-j) (duet k))))
    (l : i<177*(n+1-j)) : ¬alarm.fires (run x i) := by
  rw [trace _ u]
  rcases p with h|h
  · subst n
    rw [Nat.sub_self,Hit,show (cmd .set).ticks=177 from rfl]
    rintro (⟨_,e,_⟩|⟨a,e,_⟩)
    · contradiction
    omega
  subst n
  rw [show j+1-j=1 by omega,Hit,show (cmd .set).ticks=177 from rfl]
  rintro (⟨_,e,_⟩|⟨a,e,r⟩)
  · contradiction
  rw [grow,show copies .flip 0 (duet k)=duet k from rfl,Hit,
    show peek (duet k)=.flip from rfl,show (cmd .flip).ticks=177 from rfl] at r
  rcases r with ⟨_,_,q,_⟩|⟨_,q,_⟩
  · contradiction
  omega

theorem alternate_date (f : Nat → Bool) (n k : Nat)
    (h : Live x 0 true (preload (program f n k))) :
    ∃ j, (j=n ∨ j+1=n) ∧ run x (177*j) (-3)=true ∧
    ∀ t, alarm.fires (run (change (run x (177*j))) t) ↔
      (177*j+t=177*(n+1) ∧ value f n=true) ∨
      (177*j+t=177*(n+1)+177*179+179*(k+1) ∧ value f n=false) := by
  obtain ⟨j,p,q,u,v⟩ := redirect f n k h
  refine ⟨j,p,q,?_⟩
  intro t
  by_cases l : t<177*(n+1-j)
  · exact iff_of_false (earlier p u l) (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,trace _ v,dates]
  have a : 177*j+(177*(n+1-j)+i)=177*(n+1)+i := by omega
  rw [a,Nat.add_assoc (177*(n+1)) (177*179) _]
  simp

end Rule30.Two.Expand.Signal
