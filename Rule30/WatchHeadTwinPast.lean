import Rule30.WatchHeadTwinSource

/-! A two-tick pop in the prepared prefix. The current tape and
phase can be recovered from one row using the rightmost one and
a bounded window of rays below it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
open Sieve.Blocks (still)
open Watched.Control.Motion.Vault (Ray.walk)
open Center.Reverse (word short)

def past (k : Nat) (p : Key) :=
  Quick.Seven.Library.Steer.Back.repair Sieve.Blocks.blank (2*k) 70 (start p)

theorem topEdge (p : Key) : Rightmost (start p) Sieve.Blocks.blank 70 := by
  constructor
  · rw [show (70:Int)=48+↑(22:Nat) by decide,top]
    unfold Sieve.Blocks.blank
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel
  intro i h
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=48+↑j := ⟨(i-48).toNat,by omega⟩
  rw [top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show upper p<2^23 by rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem rewound (k : Nat) (p : Key) :
    run (past k p) (2*k)=start p ∧
    ∀ t≤2*k, ∀ i>(70:Int)-2*↑k+↑t, run (past k p) t i=false := by
  have g := Quick.Seven.Library.Steer.Back.restore (x:=Sieve.Blocks.blank) (r:=70) (t:=2*k)
    (y:=start p) (by rw [still];exact (topEdge p).2)
  refine ⟨g.1,?_⟩
  intro t h i l
  rw [past,g.2 t h i (by omega),still]
  rfl

theorem silentBefore (k : Nat) (p : Key) (t : Nat) (h : t<2*k) :
    ¬alarm.fires (run (past k p) t) := by
  apply clear (d:=2*k-t) (p:=p)
  · rw [←run_add,Nat.add_sub_of_le (by omega),(rewound _ _).1]
  · intro i l
    exact (rewound k p).2 _ (by omega) _ (by omega)
  omega

theorem remaining {u k t : Nat} (h : k=u+t) (p : Key) :
    run (past k p) (2*u)=past t p := by
  apply Sieve.Blocks.unique (r:=70-2*↑t) (t:=2*t)
  · intro i hi
    rw [(rewound k p).2 _ (by omega) _ (by omega)]
    exact ((rewound t p).2 0 (by omega) i (by omega)).symm
  rw [←run_add,←Nat.mul_add,←h,(rewound k p).1,(rewound t p).1]

theorem edge (k : Nat) (p : Key) : Rightmost (past k p) Sieve.Blocks.blank (70-2*↑k) := by
  have h : past k p≠Sieve.Blocks.blank := by
    intro e
    have g := (rewound k p).1
    rw [e,still] at g
    exact (topEdge p).1 (congrFun g.symm _)
  obtain ⟨j,q⟩ := exists_rightmost (r:=70-2*↑k) h
    (fun i l => (rewound k p).2 0 (by omega) i (by omega))
  have w := q.after (2*k)
  rw [still,(rewound k p).1] at w
  have z := w.unique (topEdge p)
  rw [show (70:Int)-2*↑k=j by omega]
  exact q

def data (x : Row) (r : Int) :=
  Ray.walk (Center.Reverse.word x (r-22) 23) (70-r).toNat

theorem retained (k : Nat) (p : Key) :
    data (past k p) (70-2*↑k)=upper p := by
  let a : Int := 70-2*↑k-22
  have h : Fast.Top (past k p) a (Center.Reverse.word (past k p) a 23) := by
    intro j
    by_cases q : j<23
    · exact (Center.word_bit _ _ q).symm
    rw [show past k p (a+↑j)=false from (edge k p).2 _ (by unfold a;omega)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rw [data,show (70-((70:Int)-2*↑k)).toNat=2*k by omega]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [←h.run (2*k) j,Ruler.frame,(rewound k p).1,←top p j]
  congr 1
  unfold a
  omega

def decode (x : Row) (r : Int) :=
  let w := data x r
  state ((70-r).toNat/2) (w.testBit 14, !(w.testBit 7 ^^ w.testBit 14))

theorem decoded {k : Nat} {p : Key} {r : Int} (h : Rightmost (past k p) Sieve.Blocks.blank r) :
    decode (past k p) r=state k p := by
  have z : ((upper p).testBit 14, !((upper p).testBit 7 ^^ (upper p).testBit 14))=p := by
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> decide +kernel
  rw [h.unique (edge _ _),decode,retained,
    show ((70:Int)-(70-2*↑k)).toNat/2=k by omega]
  exact congrArg (state k) z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Twin
