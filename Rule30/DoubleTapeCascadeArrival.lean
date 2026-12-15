import Rule30.DoubleTapeCascadePull

/-! Attach the live geometric endpoint to an infinite operand.
The inverse prepares the operand for a chosen date. An independent
endpoint distance sets the actual control bit at that date. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler Gapped

def Armed (x : Row) (ds : List Digit) (n m : Nat) :=
  Endpoint x (2*m) ∧ ∀ i<200, x i=quiet ds n i

def timed (ds : List Digit) (n m : Nat) := clear (quiet ds n) (marker (2*m))

variable {x : Row} {ds : List Digit} {n m : Nat}

theorem timed.ready (ds : List Digit) (n m : Nat) : Armed (timed ds n m) ds n m := by
  have given : Endpoint (clear base (marker (2*m))) (2*m) := by
    simpa only [load,template,List.length_nil,scale,Nat.one_mul,Nat.mul_zero,aim] using
      (load.ready [] (2*m)).1
  obtain ⟨z,e,l⟩ := given
  refine ⟨⟨z,⟨?_,?_⟩,l⟩,?_⟩
  · rw [timed,clear,quiet.upper _ _ _ (by decide)]
    exact e.1
  · intro j hi
    rw [timed,clear,quiet.upper _ _ _ (by omega)]
    exact e.2 j hi
  intro i hi
  exact if_neg (by unfold marker;omega)

theorem Armed.before (s : Armed x ds n m) (t : Nat) (le : t≤4040*m) :
    ∀ i<200, frame x t i=frame (quiet ds n) t i := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact s.2
  | succ t ih =>
    obtain ⟨a,b⟩ := s.1.wall t (by omega)
    have e := Ruler.front base.edge t
    rw [phase] at e
    have all (k : Int) (hi : k≤201) : frame x t k=frame (quiet ds n) t k := by
      by_cases low : k<200
      · exact ih (by omega) _ low
      rw [Ruler.same (quiet.upper ds n) _ _ (by omega)]
      rcases (show k=200 ∨ k=201 by omega) with rfl|rfl
      · exact a.trans ((show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ e.1).symm
      exact b.trans (e.2 _ (by decide)).symm
    intro i hi
    rw [add,add,tick,tick,all i (by omega),all (i+1) (by omega),all (i+2) (by omega)]

theorem Armed.launch (s : Armed x ds n m) (le : n≤m) :
    let z := frame x (4040*n+1)
    z 200=decide (n=m) ∧ z 201=true ∧ ∀ i<200, z i=stream 200 ds i := by
  have ep := s.1.step (m:=2*n) (by omega)
  rw [show 2020*(2*n)=4040*n by omega] at ep
  obtain ⟨a,b,c,d⟩ := ep.bits
  rw [decide_eq_decide.mpr (by omega : 2*m-2*n=0 ↔ n=m)] at c
  have top (k : Int) (hi : k≤201) : frame x (4040*n) k=frame (quiet ds n) (4040*n) k := by
    by_cases low : k<200
    · exact s.before _ (by omega) _ low
    have r := base.returns.repeatAt (20*n) 0 k (by omega)
    rw [Nat.add_zero,Ruler.origin,show 202*(20*n)=4040*n by omega] at r
    rw [Ruler.same (quiet.upper ds n) _ _ (by omega),r]
    rcases (show k=200 ∨ k=201 by omega) with rfl|rfl
    · exact a
    exact b.trans (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [add,tick,a,show (200:Int)+1=201 by decide,show (200:Int)+2=202 by decide,b,c]
    cases decide (n=m) <;> decide
  · rw [add,tick,b,show (201:Int)+2=203 by decide,d,Bool.or_true]
    rfl
  intro i hi
  rw [←quiet.done ds n i hi,add,add,tick,tick,top i (by omega),top (i+1) (by omega),
    top (i+2) (by omega)]

theorem Armed.train (s : Armed x ds n m) (le : n≤m) (k : Nat) :
    Train (frame x (4040*n+1)) 200 (ds ++ List.replicate k 0) := by
  obtain ⟨_,guard,eq⟩ := s.launch le
  exact stream.train eq guard k

/-- All high zero digits are genuine stages of this one physical
installation, including arbitrarily many beyond the finite patch. -/
theorem Armed.run {b : Nat} (s : Armed x (digits b (width b)) n m) (le : n≤m)
    (k : Nat) (lo : width b≤k) :
    let z := frame x (4040*n+1)
    opening z 200 k=b ∧ z 200=decide (n=m) ∧
    last z 200 k=decide (n=m ∧ b=0) ∧
    closing z 200 k+(z 200).toNat=b+4^k*(last z 200 k).toNat := by
  have init (ds : List Digit) (r : Nat) : value (ds ++ List.replicate r 0)=value ds := by
    induction ds with
    | nil =>
      simp only [List.nil_append,value]
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ,value,ih];rfl
    | cons d ds ih => rw [List.cons_append,value,value,ih]
  have e := (s.train le (k-width b)).correct
  rw [List.length_append,digits.length,List.length_replicate,Nat.add_sub_of_le lo,
    init,digits.valueOf b _ (width.fits b)] at e
  have flag := (s.launch le).1
  refine ⟨e.1,flag,e.2.1.trans ?_,e.2.2⟩
  rw [flag,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]

/-- Bring a later endpoint to the sampling date with one clear.
Its original cell remains untouched. -/
theorem timed.shorten (ds : List Digit) (n m : Nat) (lt : n<m) :
    let x := timed ds n m
    let j := marker (2*n)
    x j=true ∧ Armed (clear x j) ds n n := by
  let j := marker (2*n)
  have low : j<marker (2*m) := by unfold j marker;omega
  have hi : 200<j := by unfold j marker;omega
  have e := (timed.ready ds n n).1
  obtain ⟨y,f,l⟩ := e
  let z := clear y (marker (2*m))
  refine ⟨?_,⟨z,⟨?_,?_⟩,?_,⟨?_,⟨0,by decide,
    fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩,?_⟩
  · rw [timed,clear,if_neg (by omega),quiet.upper _ _ _ (by omega),
      base,if_neg (by omega),stock,bit.same (j:=93) (by unfold marker;omega)]
    decide
  · have a := f.1
    rw [timed,clear,if_neg (by omega)] at a
    unfold z
    rw [clear,if_neg (by omega),timed,clear,if_neg (by omega),clear,if_neg (by omega)]
    exact a
  · intro k hk
    have a := f.2 k hk
    rw [timed,clear] at a
    unfold z
    rw [clear,clear,timed,clear,←a]
    by_cases equal : k=marker (2*n)
    · rw [if_pos equal,if_neg (by omega),if_pos equal]
    rw [if_neg equal,if_neg equal]
  · exact l.1
  · intro i h
    change i<5 at h
    unfold z
    rw [clear,if_neg (by unfold marker;omega)]
    exact l.2.1.1 i h
  · intro i h
    unfold z
    rw [clear,if_neg (by unfold marker;omega)]
    exact l.2.2 _ h
  intro i h
  rw [clear,if_neg (by omega)]
  exact (timed.ready ds n m).2 i h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
