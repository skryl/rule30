import Rule30.DoubleRelayBobbinWeaveAperiodic

/-! Arbitrary finite global decisions remain possible with the
first input letter fixed high. The leading letter is regenerated
at every later sweep and never disappears. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem undelay {x : Ray} {k : Nat} (h : Quiet k (delay x)) : Quiet k x := by
  induction k generalizing x with
  | zero =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,fun i l => a (i+1) (by omega)⟩
  | succ k ih => rw [Quiet,sum_delay] at h;exact ih h

theorem same_head (p a : Bool) (u v : Word) (l : u.length=v.length)
    (h : ∀j,j<u.length → control p (a::u) (j+1)=control p (a::v) (j+1)) : u=v := by
  have z := order p (a::u) (a::v) (by simp [l]) u.length h
  have e : add (bits (a::u)) (bits (a::v))=delay (add (bits u) (bits v)) := by
    funext i
    cases i with
    | zero => simp [delay,bits,add]
    | succ i => rfl
  rw [e] at z
  apply equal l
  apply determined (b:=undelay z)
  intro i t
  rw [add,outside _ _ t,outside v i (by omega)]
  rfl

private theorem extend (p : Bool) (w : Word) (a : Bool) :
    ∃b : Bool,∃v : Word,v.length=w.length ∧ report p (b::v) w.length=w ∧
      control p (b::v) (w.length+1)=a := by
  obtain ⟨u,l,d⟩ := onto p (w++[a])
  rw [List.length_append,List.length_singleton] at l d
  cases u with
  | nil => simp at l
  | cons b v =>
    refine ⟨b,v,by simpa using l,?_,?_⟩
    · apply List.ext_getElem?
      intro i
      by_cases h : i<w.length
      · have q := congrArg (fun s => s[i]?) d
        dsimp only at q
        rw [List.getElem?_append_left h,report,List.getElem?_ofFn,dif_pos (show i<w.length+1 by omega)] at q
        rw [report,List.getElem?_ofFn,dif_pos h]
        exact q
      rw [List.getElem?_eq_none (by simp [report];omega),List.getElem?_eq_none (by omega)]
    have q := congrArg (fun s => s[w.length]?) d
    dsimp only at q
    rw [report,List.getElem?_ofFn,dif_pos (Nat.lt_succ_self _)] at q
    simpa using q

theorem leading (p : Bool) (w : Word) :
    ∃v : Word,v.length=w.length ∧ report p (true::v) w.length=w := by
  obtain ⟨a,u,l,h,d⟩ := extend p w false
  obtain ⟨b,v,j,g,e⟩ := extend p w true
  cases a with
  | true => exact ⟨u,l,h⟩
  | false =>
    cases b with
    | true => exact ⟨v,j,g⟩
    | false =>
      have z : u=v := by
        apply same_head p false _ _ (l.trans j.symm)
        intro i t
        rw [l] at t
        have q := congrArg (fun s => s[i]?) (h.trans g.symm)
        simpa [report,List.getElem?_ofFn,t] using q
      rw [z,e] at d
      contradiction

theorem leading_tape (p : Bool) (u : Word) (k : Nat) : ∃v,tape p (true::u) k=true::v := by
  induction k with
  | zero => exact ⟨u,rfl⟩
  | succ k ih =>
    obtain ⟨v,d⟩ := ih
    rw [tape,next,action,d,prefixes,stretch,List.flatMap_cons]
    cases control p (true::u) k <;> exact ⟨_,rfl⟩

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
