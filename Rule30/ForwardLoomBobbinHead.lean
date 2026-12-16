import Rule30.ForwardLoomBobbinCycle

/-! All five individual commands in a block have a genuine head
unless the entire block is empty. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Ivy.Fifo (Word line takeOne table tick)

def heads : Bool → Mode → Word
  | true,.x | true,.f => X
  | true,.y => Y
  | true,.w => W
  | true,.z => Z
  | true,.g => B
  | false,.g => X
  | false,.h => B
  | false,.x | false,.y | false,.w | false,.z | false,.f => P
  | _,_ => O

def tip (w : Word) := w.head?.getD false
def final (d k : Nat) := decide (k%span d=pads d)

theorem length (u : Bool) (i : Mode) : (heads u i).length=5 := by cases u <;> cases i <;> rfl

variable {d j k : Nat} {i : Mode}

theorem front (a : Safe d j i) (q : i≠.e) :
    ∃v,tape d j i=heads (decide (j=pads d)) i++v := by
  by_cases l : i=.d
  · subst i
    have e := a.2 rfl
    rw [tape,show 5*(d+1-j)=5+5*(d+1-(j+1)) by omega,zeros.five]
    cases decide (j=pads d) <;> exact ⟨_,rfl⟩
  by_cases e : j=pads d
  · subst j
    cases i <;> try contradiction
    all_goals simp only [tape,caps,Nat.sub_self,copies,List.nil_append,List.append_assoc,
      decide_true,heads]
    all_goals try exact ⟨_,rfl⟩
  have u : pads d-j=pads d-(j+1)+1 := by have := a.1;unfold span at this;omega
  cases i <;> try contradiction
  all_goals simp only [tape,caps,u,copies,List.append_assoc,decide_eq_false e,heads]
  all_goals exact ⟨_,rfl⟩

theorem offset (w b v : Word) (n r : Nat) (a : line source w n=b++v) (l : r<b.length) :
    line source w (n+r)≠[] ∧ tip (line source w (n+r))=b[r]?.getD false := by
  induction r generalizing b v n with
  | zero =>
    cases b with
    | nil => simp at l
    | cons c cs => rw [Nat.add_zero,a]; exact ⟨by simp,rfl⟩
  | succ r ih =>
    cases b with
    | nil => simp at l
    | cons c cs =>
      rw [List.length_cons] at l
      have e : line source w (n+1)=cs++(if c then v++table source n else v) := by
        rw [tick,a]
        cases c <;> simp [takeOne,List.append_assoc]
      rw [show n+(r+1)=n+1+r by omega]
      exact ih cs _ _ e (by omega)

theorem blank (w : Word) (n r : Nat) (a : line source w n=[]) : line source w (n+r)=[] := by
  induction r with
  | zero => exact a
  | succ r ih => rw [←Nat.add_assoc,tick,ih];rfl

theorem empty (d : Nat) (i : Mode) (k : Nat) (r : Fin 5) :
    line source (seed d i) (5*k+r.val)=[] ↔ track d i k=.e := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro q
    obtain ⟨v,e⟩ := front (safe d i k) q
    exact (offset _ _ v _ r.val ((exact d i k).trans e) (by rw [length];exact r.isLt)).1 h
  intro h
  apply blank
  rw [exact,h,tape]

theorem reading (d : Nat) (i : Mode) (k : Nat) (r : Fin 5) :
    tip (line source (seed d i) (5*k+r.val))=
      (heads (final d k) (track d i k))[r.val]?.getD false := by
  by_cases q : track d i k=.e
  · rw [q,(empty d i k r).mpr q]
    exact (show ∀u : Bool,∀s : Fin 5,tip []=(heads u .e)[s.val]?.getD false by decide) _ _
  obtain ⟨v,e⟩ := front (safe d i k) q
  exact (offset _ _ v _ r.val ((exact d i k).trans e) (by rw [length];exact r.isLt)).2

theorem terminalTime (d t : Nat) :
    line source (seed d .w) t=[] ↔ 26*pads d+22≤t := by
  have h := empty d .w (t/5) ⟨t%5,by omega⟩
  rw [terminal,show 5*(t/5)+(⟨t%5,by omega⟩:Fin 5).val=t by change 5*(t/5)+t%5=t;omega] at h
  rw [h,←count]
  omega

theorem persistent (l : Live i) (d t : Nat) : line source (seed d i) t≠[] := by
  have h := empty d i (t/5) ⟨t%5,by omega⟩
  rw [show 5*(t/5)+(⟨t%5,by omega⟩:Fin 5).val=t by change 5*(t/5)+t%5=t;omega] at h
  exact fun e => (live l d (t/5)).ne (h.mp e)

end Rule30.ForwardLoom.Bobbin
