import Rule30.DoubleRelayBobbinTrackPulseCountAlarm

/-! A receiver can find the last actual marker of each delivery with
a fixed lookahead. A high result advances it by eight ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock)
set_option Elab.async false

def stop (q : Pair) (e : Edit) := if verdict e q then 87 else 95

def last (X : Nat → Row) (t : Nat) :=
  Plan.mark X t ∧ ∀s,t<s → s≤t+18 → ¬Plan.mark X s

private theorem final (q : Pair) (e : Edit) :
    pulse q (stop q e) ∧ high q e (stop q e)=true := by
  unfold stop
  cases z : verdict e q
  · exact ⟨lastLow _,by simp [high,z]⟩
  exact ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),rfl⟩

private theorem lastBound {q : Pair} {e : Edit} {k : Nat} (h : pulse q k)
    (a : high q e k=true) : k≤stop q e := by
  have l := smallPulse h
  rw [stop]
  split
  · next v =>
    have s : k≠95 := by intro d; simp [high,v,d] at a
    have r : q.1.toNat≤1 := by cases q.1 <;> decide
    have t : q.2.toNat≤1 := by cases q.2 <;> decide
    rcases h with p|⟨j,p,rfl⟩ <;> unfold port left right at p <;> omega
  exact l

private theorem bridge {q : Pair} {e : Edit} {k : Nat} (h : pulse q k)
    (a : high q e k=true) (d : k≠stop q e) :
    ∃j,pulse q j ∧ high q e j=true ∧ k<j ∧ j≤k+18 := by
  have z := lastBound h a
  have r : q.1.toNat≤1 := by cases q.1 <;> decide
  have t : q.2.toNat≤1 := by cases q.2 <;> decide
  rcases h with p|⟨j,p,rfl⟩
  · by_cases u : k=87
    · exact ⟨_,(final q e).1,(final q e).2,by omega,by unfold stop;split <;> omega⟩
    exact ⟨k+8,Or.inr ⟨_,p,rfl⟩,by simp [high,show k+8≠95 by omega],by omega,by omega⟩
  have s : j≠87 := by
    have b : stop q e ≤ 95 := by unfold stop; split <;> omega
    omega
  have y : ∃m,port q m ∧ j+8<m ∧ m≤j+8+18 := by
    rcases p with rfl|rfl|rfl|rfl|rfl
    · exact ⟨left q,Or.inr (Or.inl rfl),by unfold left;omega,by unfold left;omega⟩
    · exact ⟨44,Or.inr (Or.inr (Or.inl rfl)),by unfold left;omega,by unfold left;omega⟩
    · exact ⟨right q,Or.inr (Or.inr (Or.inr (Or.inl rfl))),by unfold right;omega,
        by unfold right;omega⟩
    · exact ⟨87,Or.inr (Or.inr (Or.inr (Or.inr rfl))),by unfold right;omega,
        by unfold right;omega⟩
    contradiction
  obtain ⟨m,p',l,f⟩ := y
  exact ⟨m,Or.inl p',by simp [high,show m≠95 by have := small p';omega],l,f⟩

variable {w : Stock} {x : Row}

def date (n : Nat) (q : Pair) (f : Edits) := start n + stop q (f n)

theorem service (g : (plan w).Installed x) (f : Edits) (t : Nat) :
    last (trace w x f) t ↔ ∃n q,w n=some q ∧ t=date n q f := by
  constructor
  · rintro ⟨m,l⟩
    obtain ⟨i,p,k,a,b,c,rfl⟩ := (marks g f t).mp m
    refine ⟨i,p,a,?_⟩
    by_cases u : k=stop p (f i)
    · rw [date,u]
    obtain ⟨j,v,r,s,h⟩ := bridge b c u
    exact False.elim (l (start i+j) (by omega) (by omega) ((marks g f _).mpr
      ⟨i,p,j,a,v,r,rfl⟩))
  rintro ⟨n,q,g₀,rfl⟩
  have e := final q (f n)
  refine ⟨(marks g f _).mpr ⟨n,q,_,g₀,e.1,e.2,rfl⟩,?_⟩
  intro s l u m
  obtain ⟨i,p,k,a,b,c,rfl⟩ := (marks g f _).mp m
  have h := smallPulse b
  have d := smallPulse e.1
  have z : n=i := by unfold date start at l u; omega
  subst i
  have y := Option.some.inj (g₀.symm.trans a)
  subst p
  have := lastBound b c
  unfold date at l
  omega

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
