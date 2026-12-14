import Rule30.CompassRingTrial

/-!
Strobe every 32 ticks in the existing frame. A new record means
the blank run immediately below ray −2 beats every earlier one.
No tap number, period level or launch predicate enters this test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Peak
open HeadPilot (q live)

def deeper (x y : Row) : Prop :=
  ∃ i<q.source, y i=true ∧ ∀ r, i≤r → r<q.source → x r=false

def crest (x : Row) (t : Nat) : Prop :=
  ∀ u<t, deeper (q.after x t) (q.after x u)

structure Link (x : Row) (t u : Nat) : Prop where
  first : crest x t
  last : crest x u
  before : t<u
  next : ∀ v, t<v → v<u → ¬crest x v

def level (s : Nat) := Gray.index (s-1)
def gap (s : Nat) := 2^level s

variable {s t u v r j : Nat} {x : Row}

theorem factor (h : 0<s) : ∃ m, s=gap s*(2*m+1) := by
  obtain ⟨m,e⟩ := Gray.boundary (s-1)
  rw [Nat.sub_add_cancel h] at e
  exact ⟨m,e⟩

theorem divides (h : 0<s) (j : Nat) : 2^j∣s ↔ j≤level s := by
  have a := Gray.reached (s-1) j
  rw [Nat.sub_add_cancel h] at a
  exact a

theorem covers (h : 0<s) : gap s∣s := (divides h _).mpr (Nat.le_refl _)

theorem tapped (h : 0<s) : q.touch (live s) (level s) := by
  obtain ⟨m,e⟩ := factor h
  have a : q.touch (q.stream s) (level s) := by
    have g : q.touch (q.stream (gap s*(2*m+1))) (level s) := q.tagged _ _
    rwa [←e] at g
  exact ⟨(reset ..).mpr (covers h),by rw [lower _ _ (left _)];exact a.2⟩

theorem deeper_iff (a : 0<s) (b : 0<r) :
    deeper (live s) (live r) ↔ level r<level s := by
  have p := tapped a
  have v := tapped b
  have g := ((q.blank ..).mp p.1).2
  have h := ((q.blank ..).mp v.1).2
  have ls := q.geometry (level s)
  have lr := q.geometry (level r)
  constructor
  · rintro ⟨i,hi,e,f⟩
    have le : i≤q.tap (level r) := by
      apply Classical.byContradiction
      intro gt
      have := h i (by omega) hi
      rw [e] at this
      contradiction
    have lt : q.tap (level s)<i := by
      apply Classical.byContradiction
      intro ge
      have := f (q.tap (level s)) (by omega) (by omega)
      rw [p.2] at this
      contradiction
    rcases Nat.lt_trichotomy (level r) (level s) with k|k|k
    · exact k
    · rw [k] at le;omega
    have := q.decreasing k
    omega
  intro k
  have := q.decreasing k
  exact ⟨q.tap (level r),by omega,v.2,fun i lo hi => g i (by omega) hi⟩

theorem higher (hs : 0<s) :
    deeper (q.after (live s) t) (q.after (live s) u) ↔
      level (s+u)<level (s+t) := by
  rw [advance,advance,deeper_iff (by omega) (by omega)]

theorem record_iff (hs : 0<s) :
    crest (live s) t ↔ t<gap (s+t) := by
  have d := covers (show 0<s+t by omega)
  constructor
  · intro a
    let m := gap (s+t)
    have p : 0<m := Nat.two_pow_pos _
    apply Classical.byContradiction
    intro high
    have g := (higher hs).mp (a (t-m) (by omega))
    have e : m∣s+(t-m) := by
      rw [show s+(t-m)=s+t-m by unfold m;omega]
      exact Nat.dvd_sub d (Nat.dvd_refl _)
    have b := (divides (by omega : 0<s+(t-m)) (level (s+t))).mp e
    omega
  intro a i hi
  apply (higher hs).mpr
  apply Nat.lt_of_not_ge
  intro ge
  have v := (divides (by omega : 0<s+i) _).mpr ge
  have e : gap (s+t)∣t-i := by
    rw [show t-i=s+t-(s+i) by omega]
    exact Nat.dvd_sub d v
  have := Nat.le_of_dvd (by omega : 0<t-i) e
  omega

theorem doubles (h : 0<s) : gap s*2≤gap (s+gap s) := by
  obtain ⟨m,e⟩ := factor h
  have d : 2^(level s+1)∣s+gap s := by
    refine ⟨m+1,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*(m+1)=2*m+1+1 by omega,Nat.mul_succ]
    exact congrArg (·+gap s) e
  have g := (divides (by omega : 0<s+gap s) _).mp d
  rw [gap,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) g

theorem following (hs : 0<s) (h : crest (live s) t) :
    Link (live s) t (t+gap (s+t)) := by
  have a := (record_iff hs).mp h
  have pos : 0<gap (s+t) := Nat.two_pow_pos _
  refine ⟨h,(record_iff hs).mpr ?_,by omega,?_⟩
  · have d := doubles (show 0<s+t by omega)
    rw [←Nat.add_assoc]
    omega
  intro v lo hi g
  have b := (higher hs).mp (g t lo)
  have d := (divides (by omega : 0<s+v) _).mpr (Nat.le_of_lt b)
  have e : gap (s+t)∣v-t := by
    rw [show v-t=s+v-(s+t) by omega]
    exact Nat.dvd_sub d (covers (by omega))
  have := Nat.le_of_dvd (by omega : 0<v-t) e
  omega

theorem Link.unique (a : Link x t u) (b : Link x t v) : u=v := by
  rcases Nat.lt_trichotomy u v with l|l|l
  · exact False.elim (b.next _ a.before l a.last)
  · exact l
  exact False.elim (a.next _ b.before l b.last)

theorem pair_iff (hs : 0<s) :
    Link (live s) t u ↔ t<gap (s+t) ∧ u=t+gap (s+t) := by
  constructor
  · intro h
    exact ⟨(record_iff hs).mp h.first,h.unique (following hs h.first)⟩
  rintro ⟨l,rfl⟩
  exact following hs ((record_iff hs).mpr l)

end Rule30.Rotor.Front.Pair.Compass.Ring.Peak
