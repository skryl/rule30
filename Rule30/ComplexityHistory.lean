import Rule30.BobbinRelayRailFifteenGrowthRepeat

/-!
A Rule 30 boundary history acts faithfully on all possible continuations.
On a blank continuation the last two sites of the expanding cone recover
the earliest applied trit. A single high at ray zero recovers the length.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.History
open RingScan Carry Shadow.Control Fifteen.Branch.Pick.Short.Growth
set_option Elab.async false

def clear : Tape := fun _ => false

/-- The two outer rays encode a carry, with no more highs beyond them. -/
def Edge (x : Tape) (n : Nat) (c : Carry) : Prop :=
  x n = c.opened ∧ x (n+1) = c.bit ∧ ∀i, n+1 < i → x i = false

variable {x : Tape} {n : Nat} {a b : Carry} {p q : Trace}

theorem initial (c : Carry) : Edge (fill c clear) 0 c := by
  refine ⟨?_,?_,?_⟩
  · cases c <;> rfl
  · cases c <;> rfl
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [Nat.add_comm]
  rfl

theorem advance (e : Edge x n a) (c : Carry) : Edge (fill c x) (n+2) a := by
  rcases e with ⟨lo,hi,z⟩
  refine ⟨?_,?_,?_⟩
  · rw [fill,push,z _ (by omega),hi,lo]
    cases a <;> rfl
  · rw [show n+2+1=n+1+2 by omega,fill,push,z _ (by omega),z _ (by omega),hi]
    cases a <;> rfl
  intro i l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [Nat.add_comm,fill,push,z _ (by omega),z _ (by omega),z _ (by omega)]
  rfl

theorem travels (e : Edge x 0 a) (u : Trace) :
    Edge (fillTrace u x) (2*u.length) a := by
  induction u with
  | nil => exact e
  | cons c u ih =>
    rw [List.length_cons,Nat.mul_succ,fillTrace]
    exact advance ih c

theorem size (h : ∀s,fillTrace p s=fillTrace q s) : p.length=q.length := by
  have le (u v : Trace) (eq : ∀s,fillTrace u s=fillTrace v s) : u.length ≤ v.length := by
    have e := travels (initial hot) u
    have g := travels (initial hot) v
    by_cases l : u.length ≤ v.length
    · exact l
    have f := e.2.1
    rw [eq,g.2.2 _ (by omega)] at f
    contradiction
  exact Nat.le_antisymm (le p q h) (le q p (fun s => (h s).symm))

theorem distinguish (l : p.length=q.length)
    (h : fillTrace p (fill a clear)=fillTrace q (fill b clear)) : a=b := by
  have e := travels (initial a) p
  rw [l,h] at e
  have g := travels (initial b) q
  have u := e.1.symm.trans g.1
  have v := e.2.1.symm.trans g.2.1
  cases a <;> cases b <;> first | rfl | contradiction

theorem last (p : Trace) (c : Carry) (s : Tape) :
    fillTrace (p++[c]) s = fillTrace p (fill c s) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,fillTrace,fillTrace,ih]

theorem reverse (u v : Trace)
    (h : ∀s,fillTrace u.reverse s=fillTrace v.reverse s) : u=v := by
  have l := size h
  simp only [List.length_reverse] at l
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero l.symm).symm
  | cons c u ih =>
    cases v with
    | nil => simp at l
    | cons d v =>
      simp only [List.reverse_cons,last] at h
      simp only [List.length_cons,Nat.succ.injEq] at l
      have e := distinguish (p:=u.reverse) (q:=v.reverse) (by simpa using l) (h clear)
      subst d
      have r : u=v := ih v (fun s => by simpa only [Repeat.fillSend] using h (send c s)) l
      rw [r]

theorem faithful (h : ∀s,fillTrace p s=fillTrace q s) : p=q := by
  simpa using congrArg List.reverse (reverse p.reverse q.reverse (by simpa using h))

theorem preloads (h : ∀s,Repeat.unscan p s=Repeat.unscan q s) : p=q := by
  apply faithful
  intro s
  have e := Repeat.unpacked p s
  rw [h] at e
  exact (Repeat.packed q _).symm.trans (congrArg (fillTrace q) e)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.History
