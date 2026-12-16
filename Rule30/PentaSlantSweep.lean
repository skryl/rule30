import Rule30.PentaVeilRun

/-! A two-rule cyclic tag source. List each high head's phase in its
order of consumption. From one complete sweep to the next, a zero
in the list appends the running phase and a one toggles it. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word line table)
set_option Elab.async false

def token (p : Bool) : Word := if p then [false] else [true,false]
def phase (k : Nat) : Bool := decide (k%2=1)
def source : CTS.Program where
  size := 2
  positive := by decide
  rules i := token (phase i.val)

def tape := line source
def drains (w : Word) := Halts CTS.next CTS.halted (CTS.initial source w)
def produced (v : Word) := v.flatMap token
def highs (k : Nat) : Word → Word
  | [] => []
  | b::w => if b then phase k :: highs (k+1) w else highs (k+1) w

theorem later (k : Nat) : phase (k+1)=(!phase k) := by
  by_cases h : k%2=1
  · rw [phase,phase,decide_eq_true h,decide_eq_false (by omega)]
    rfl
  rw [phase,phase,decide_eq_false h,decide_eq_true (by omega)]
  rfl

theorem selected (k : Nat) : table source k=token (phase k) := by
  change token (phase (k%2))=_
  simp [phase]

theorem concat (k : Nat) (v w : Word) :
    highs k (v++w)=highs k v++highs (k+v.length) w := by
  induction v generalizing k with
  | nil => rfl
  | cons b v ih =>
    rw [List.cons_append,highs,highs,ih,List.length_cons,show k+1+v.length=k+(v.length+1) by omega]
    cases b <;> rfl

theorem block (w : Word) (k : Nat) (u v : Word) (e : tape w k=u++v) :
    tape w (k+u.length)=v++produced (highs k u) := by
  induction u generalizing k v with
  | nil => simpa [highs,produced] using e
  | cons b u ih =>
    rw [List.cons_append] at e
    have g : tape w (k+1)=u++(v++Veil.issue source k b) := by
      rw [tape,Veil.update _ _ _ _ _ e,List.append_assoc]
    rw [List.length_cons,show k+(u.length+1)=k+1+u.length by omega,ih _ _ g,
      List.append_assoc,highs,Veil.issue,selected]
    cases b <;> rfl

theorem sweep (w : Word) (k : Nat) :
    tape w (k+(tape w k).length)=produced (highs k (tape w k)) :=
  block w k (tape w k) [] (List.append_nil _).symm

/-- A sweep transition for arbitrary initial phase q of the output.
The names u and v stand for lists of high phases, not raw bits. -/
def Flow (q : Bool) (u : Word) (p : Bool) (v : Word) : Prop :=
  ∀ k,phase k=q → phase (k+(produced u).length)=p ∧ highs k (produced u)=v

theorem Flow.empty (q : Bool) : Flow q [] q [] := fun _ h => ⟨h,rfl⟩

theorem Flow.low (q : Bool) : Flow q [false] q [q] := by
  intro k h
  change phase (k+1+1)=q ∧ highs k [true,false]=[q]
  rw [later,later,h]
  exact ⟨Bool.not_not _,by simp [highs,h]⟩

theorem Flow.high (q : Bool) : Flow q [true] (!q) [] := by
  intro k h
  change phase (k+1)=(!q) ∧ highs k [false]=[]
  rw [later,h];exact ⟨rfl,rfl⟩

theorem Flow.join {p q r : Bool} {u v x y : Word}
    (a : Flow p u q x) (b : Flow q v r y) : Flow p (u++v) r (x++y) := by
  intro k h
  obtain ⟨l,m⟩ := a k h
  obtain ⟨g,j⟩ := b _ l
  rw [show produced (u++v)=produced u++produced v from List.flatMap_append,
    List.length_append,←Nat.add_assoc,concat,m,j]
  exact ⟨g,rfl⟩

def Present (w : Word) (k : Nat) (q : Bool) (u : Word) : Prop :=
  phase (k+(tape w k).length)=q ∧ highs k (tape w k)=u

theorem Present.next {w u v : Word} {k : Nat} {p q : Bool}
    (a : Present w k q u) (g : Flow q u p v) :
    Present w (k+(tape w k).length) p v := by
  rw [Present,sweep,a.2];exact g _ a.1

theorem Present.live {w u : Word} {k : Nat} {q : Bool}
    (a : Present w k q u) (l : u≠[]) : tape w k≠[] := by
  intro h
  apply l
  rw [←a.2,h];rfl

theorem Present.stop {w : Word} {k : Nat} {q : Bool}
    (a : Present w k q []) : drains w := by
  refine ⟨k+(tape w k).length,?_⟩
  change tape w (k+(tape w k).length)=[]
  rw [sweep,a.2];rfl

theorem Present.loop {w u : Word} {k : Nat} {q : Bool}
    (a : Present w k q u) (l : u≠[]) (g : Flow q u q u) : ¬drains w := by
  have keep (n : Nat) : ∃ j,n≤j ∧ Present w j q u := by
    induction n with
    | zero => exact ⟨k,Nat.zero_le _,a⟩
    | succ n ih =>
      obtain ⟨j,h,p⟩ := ih
      have m := List.length_pos_iff.mpr (p.live l)
      exact ⟨_,by omega,p.next g⟩
  rintro ⟨i,h⟩
  obtain ⟨j,r,p⟩ := keep (i+1)
  exact Veil.earlier_live _ _ _ (p.live l) i r h

end Rule30.Penta.Slant
