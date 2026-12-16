import Rule30.CyclicScanSource

/-! Ordinary cyclic tags (0,10) on B followed by arbitrary
pairs a0. A leading one queues one zero before the 10 blocks.
That zero shifts every generated one to the erasing phase. -/
namespace Rule30.CyclicScan.Choice

set_option Elab.async false

abbrev Word := List Bool
def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false] else [true,false]⟩
def atPhase (p : Bool) (w : Word) : CTS.Config program :=
  ⟨if p then ⟨1,by decide⟩ else ⟨0,by decide⟩,w⟩
def lead (b : Bool) : Word := if b then [false] else []
def pair (a : Bool) := [a,false]
def input (b : Bool) (w : Word) := b::w.flatMap pair
def put (a : Bool) : Word := if a then [true,false] else []
def queued (b : Bool) (w : Word) := lead b++w.flatMap put
abbrev move (c : CTS.Config program) (n : Nat) := iterateSource CTS.next c n
abbrev Stops (c : CTS.Config program) := Halts CTS.next CTS.halted c
abbrev start (b : Bool) (w : Word) := CTS.initial program (input b w)

theorem add (c : CTS.Config program) (n m : Nat) :
    move c (n+m)=move (move c n) m := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add];exact ih (CTS.next c)

theorem sweep {f g : Bool → Word} {p : Bool}
    (h : ∀ a v, move (atPhase p (f a++v)) (f a).length=atPhase p (v++g a))
    (w v : Word) :
    move (atPhase p (w.flatMap f++v)) (w.flatMap f).length=
      atPhase p (v++w.flatMap g) := by
  induction w generalizing v with
  | nil => simp [move,iterateSource]
  | cons a w ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,add,
      List.append_assoc,h,List.append_assoc,ih,List.append_assoc]

theorem pass (b : Bool) (w : Word) :
    move (start b w) (input b w).length=atPhase true (queued b w) := by
  have h (a : Bool) (v : Word) :
      move (atPhase true (pair a++v)) (pair a).length=atPhase true (v++put a) := by
    cases a <;> simp [move,iterateSource,atPhase,CTS.next,program,pair,put,List.append_assoc]
  have k : CTS.next (start b w)=atPhase true (w.flatMap pair++lead b) := by
    cases b <;> simp [CTS.initial,start,input,atPhase,CTS.next,program,lead]
  change move (CTS.next (start b w)) (w.flatMap pair).length=_
  rw [k,sweep h];rfl

theorem returns (w : Word) :
    move (atPhase true (queued false w)) (queued false w).length=atPhase true (queued false w) := by
  have h (a : Bool) (v : Word) :
      move (atPhase true (put a++v)) (put a).length=atPhase true (v++put a) := by
    cases a <;> simp [move,iterateSource,atPhase,CTS.next,program,put,List.append_assoc]
  simpa only [List.append_nil,List.nil_append] using sweep h w []

theorem skip (p : Bool) (w : Word) : CTS.next (atPhase p (false::w))=atPhase (!p) w := by
  cases p <;> simp [CTS.next,atPhase,program] <;> rfl

theorem delayed (w : Word) :
    move (atPhase true (queued true w)) (queued true w).length=atPhase false (w.flatMap lead) := by
  have h (a : Bool) (v : Word) :
      move (atPhase false (put a++v)) (put a).length=atPhase false (v++lead a) := by
    cases a <;> simp [move,iterateSource,atPhase,CTS.next,program,put,lead,List.append_assoc]
  change move (CTS.next (atPhase true (false::w.flatMap put))) (w.flatMap put).length=_
  rw [skip]
  simpa only [List.append_nil,List.nil_append] using sweep h w []

theorem zeros (p : Bool) (w : Word) :
    (move (atPhase p (w.flatMap lead)) (w.flatMap lead).length).tape=[] := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases a
    · exact ih p
    change (move (CTS.next (atPhase p (false::w.flatMap lead))) (w.flatMap lead).length).tape=[]
    rw [skip];exact ih (!p)

theorem shift (c : CTS.Config program) (n : Nat) : Stops c ↔ Stops (move c n) := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    have r : move (move c m) n=move c m := by
      have f : CTS.next (move c m)=move c m := by rw [CTS.next,show (move c m).tape=[] from h]
      induction n with
      | zero => rfl
      | succ n ih => change move (CTS.next (move c m)) n=_;rw [f,ih]
    change CTS.halted (move (move c n) m)
    rw [←add,Nat.add_comm,add,r];exact h
  rintro ⟨m,h⟩
  refine ⟨n+m,?_⟩
  change CTS.halted (move c (n+m));rw [add];exact h

theorem periodic (w : Word) : Stops (atPhase true (queued false w)) ↔ queued false w=[] := by
  let q := queued false w
  let x := atPhase true q
  constructor
  · rintro ⟨n,h⟩
    apply Classical.byContradiction
    intro a
    have p : 0<q.length := by
      exact (show ∀ l : Word, l≠[] → 0<l.length by intro l;cases l <;> simp) q a
    have t : n≤q.length*n := Nat.le_mul_of_pos_left n p
    have e (k : Nat) : move x (q.length*k)=x := by
      induction k with
      | zero => rw [Nat.mul_zero];rfl
      | succ n ih => rw [Nat.mul_succ,add,ih];exact returns w
    have r : move x (q.length*n)=move x n := by
      have f : CTS.next (move x n)=move x n := by rw [CTS.next,show (move x n).tape=[] from h]
      have g (k : Nat) : move (move x n) k=move x n := by
        induction k with
        | zero => rfl
        | succ k ih => change move (CTS.next (move x n)) k=_;rw [f,ih]
      rw [show q.length*n=n+(q.length*n-n) by omega,add,g]
    apply a
    change x.tape=[]
    rw [←e n,r];exact h
  intro z;exact ⟨0,z⟩

theorem stops (b : Bool) (w : Word) :
    Stops (start b w) ↔ b=true ∨ w.count true=0 := by
  rw [shift _ (input b w).length,pass]
  cases b
  · rw [periodic]
    change w.flatMap put=[] ↔ _
    simp only [Bool.false_eq_true,false_or]
    induction w with
    | nil => decide
    | cons a w ih =>
      rw [List.flatMap_cons,List.count_cons]
      cases a <;> simp [put,ih]
  rw [shift _ (queued true w).length,delayed]
  exact iff_of_true ⟨_,zeros false w⟩ (Or.inl rfl)

end Rule30.CyclicScan.Choice
