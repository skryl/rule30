import Rule30.WatchHeadCanalStream

/-! Actual Queue command intervals through arbitrarily long silent
prefixes of the stationary observation. Only the separation changes.
The packet itself originates at the first generated mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stream

def move (n t a : Nat) :=
  (sender n .i).RawMove (Fast.shape prog) ((sender n .i).row t) a

inductive Visit (n : Nat) : Nat → Nat → Prop
  | start : Visit n 0 0
  | more {i t a : Nat} : Visit n i t → move n t a → Visit n (i+1) (t+a)

variable {i n t a : Nat}

theorem Visit.actual (h : Visit n i t) :
    i≤t ∧ (sender n .i).State (source i) t := by
  induction h with
  | start => exact ⟨Nat.le_refl _,(sender n .i).start (w:=[true]) rfl⟩
  | more _ v ih =>
    have q := ((sender n .i).rawTransition (loaded n .i) ih.2).2 _ v
    exact ⟨by omega,q.2⟩

theorem Visit.next (h : Visit n i t) :
    ∃ a, move n t a ∧ 0<a ∧ Visit n (i+1) (t+a) := by
  obtain ⟨p,q⟩ := (sender n .i).rawTransition (loaded n .i) h.actual.2
  obtain ⟨a,u⟩ := p.mpr (live i).1
  exact ⟨a,u,(q a u).1,.more h u⟩

theorem Visit.agree (h : Visit n i t) (v : move n t a) (m : Nat) : move m t a := by
  obtain ⟨j,_,e⟩ := h.actual.2
  cases r : (source i).tape with
  | nil => exact False.elim ((live i).1 r)
  | cons b w =>
    rw [r] at e
    have p := ((sender n .i).rawMove (loaded n .i) e a).mp v
    exact ((sender m .i).rawMove (loaded m .i) (n:=t) (j:=j) (b:=b) (w:=w) e a).mpr p

theorem Visit.relocate (h : Visit n i t) (m : Nat) : Visit m i t := by
  induction h with
  | start => exact .start
  | more q v ih => exact .more ih (q.agree v _)

theorem Visit.earlier (h : Visit n i t) {j : Nat} (l : j<i) :
    ∃ u a, Visit n j u ∧ move n u a ∧ 0<a ∧ u+a≤t := by
  induction h with
  | start => omega
  | @more i t a q v ih =>
    by_cases e : j=i
    · subst j
      exact ⟨t,a,q,v,(((sender n .i).rawTransition (loaded n .i) q.actual.2).2 _ v).1,
        Nat.le_refl _⟩
    obtain ⟨u,d,r,w,m,h⟩ := ih (by omega)
    exact ⟨u,d,r,w,m,by omega⟩

theorem unbounded (k : Nat) :
    ∃ t, ∀ n≥t,
      Visit n (2*k) t ∧
      (∀ j<2*k, ∃ u a, Visit n j u ∧ move n u a ∧ 0<a ∧ u+a≤t) ∧
      (∀ j<k, (source (2*j)).tape.head?=some true ∨
        (source (2*j+1)).tape.head?=some true) ∧
      4*t<1142+129*n ∧
      Watched.Control.First (board n [true]) (1142+129*n) := by
  have all (i : Nat) : ∃ t, Visit 0 i t := by
    induction i with
    | zero => exact ⟨0,.start⟩
    | succ i ih =>
      obtain ⟨u,h⟩ := ih
      obtain ⟨a,_,_,q⟩ := h.next
      exact ⟨_,q⟩
  obtain ⟨t,h⟩ := all (2*k)
  refine ⟨t,?_⟩
  intro n l
  exact ⟨h.relocate n,fun _ e => (h.relocate n).earlier e,fun j _ => writes (2*j),
    by omega,first n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stream
