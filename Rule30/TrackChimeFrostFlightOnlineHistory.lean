import Rule30.TrackChimeFrostFlightOnlineRun

/-! Every read can be checked from the observed stream of first
failed half-hops through its last launch. No earlier command uses
any flight beyond its own end. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

variable {x y : Row} {c n m i j t : Nat} {q : Mark}

def Same (x y : Row) (c : Nat) := ∀n,n≤c → ∀s,flightTo x n s ↔ flightTo y n s

theorem Same.symm (e : Same x y c) : Same y x c := fun _ l _ => (e _ l _).symm

theorem initialSegment (h : flightTo x n i) (l : j≤i) : flightTo x n j := by
  induction i with
  | zero => rw [show j=0 by omega];exact h
  | succ i ih =>
    by_cases g : j=i+1
    · rw [g];exact h
    exact ih (((sweep _ _ _).mp h).1) (by omega)

theorem recorded (h : breaks x n i) (j : Nat) : flightTo x n j ↔ j≤i := by
  constructor
  · intro e
    by_cases l : i<j
    · have z := ((sweep _ _ _).mp (initialSegment e l)).2
      rw [h.2] at z;contradiction
    omega
  exact initialSegment h.1

theorem fromDepths (e : ∀n,n≤c → ∃i,breaks x n i ∧ breaks y n i) : Same x y c := by
  intro n l j
  obtain ⟨_,a,b⟩ := e _ l
  exact (recorded a j).trans (recorded b j).symm

theorem Same.breakAt (e : Same x y c) (l : n≤c) (h : breaks x n i) : breaks y n i := by
  have v := (e _ l _).mp h.1
  refine ⟨v,Bool.eq_false_iff.mpr (fun g => ?_)⟩
  have b := (e _ l _).mpr ((sweep _ _ _).mpr ⟨v,g⟩)
  have a := (sweep _ _ _).mp b
  rw [h.2] at a
  simp at a

theorem Same.next (e : Same x y c) (l : m≤c) (h : nextVisit x i n m) :
    nextVisit y i n m :=
  ⟨h.1,(e _ l _).mp h.2.1,fun u a b g => h.2.2 u a b ((e _ (by omega : u≤c) _).mpr g)⟩

theorem Same.wait (e : Same x y c) (l : m≤c) (h : waitFor x i n t m) :
    waitFor y i n t m := by
  induction h with
  | initial => exact .initial
  | next _ g ih => exact .next (ih (Nat.le_trans (Nat.le_of_lt g.1) l)) (e.next l g)

theorem beforeWait (h : waitFor x i n t m) : n≤m := by
  induction h with
  | initial => exact Nat.le_refl _
  | next _ g ih => exact Nat.le_trans ih (Nat.le_of_lt g.1)

theorem beforeSkip (h : skip x q n m) : n≤m := by
  cases q with
  | none => simp [skip] at h;omega
  | some i => exact beforeWait (i:=i) (t:=4) h

theorem Same.skipAt (e : Same x y c) (l : m≤c) (h : skip x q n m) : skip y q n m := by
  cases q with
  | none => exact h
  | some i => exact e.wait (i:=i) (t:=4) l h

theorem Triple.order (h : Triple x q n t m i j) : n≤t ∧ t≤m :=
  ⟨beforeSkip h.one,beforeSkip h.two⟩

theorem Same.triple (e : Same x y c) (l : m≤c) (h : Triple x q n t m i j) :
    Triple y q n t m i j := by
  have := h.order
  exact ⟨e.breakAt (by omega) h.first,e.skipAt (by omega) h.one,e.skipAt l h.two,
    e.breakAt l h.last⟩

theorem Same.pass (e : Same x y c) (l : m≤c) (h : firstPass x n i m) : firstPass y n i m :=
  ⟨e.breakAt (Nat.le_trans (Nat.le_of_lt h.2.1) l) h.1,h.2.1,(e _ l _).mp h.2.2.1,
    fun u a b g => h.2.2.2 u a b ((e u (by omega) _).mpr g)⟩

theorem Walk.order (h : Walk x q n i j m) : n≤m := by
  induction h with
  | endAt g => exact Nat.le_trans g.order.1 g.order.2
  | next _ _ _ a _ ih => exact Nat.le_trans (Nat.le_of_lt a.2.1) ih

theorem Same.walkAt (e : Same x y c) (l : m≤c) (h : Walk x q n i j m) :
    Walk y q n i j m := by
  induction h with
  | endAt g => exact .endAt (e.triple l g)
  | next g z a f j ih =>
    have h := Nat.le_trans j.order l
    exact .next (e.triple (Nat.le_trans a h) g) z a (e.pass h f) (ih l)

theorem Same.selectAt (e : Same x y c) (l : m≤c) (h : select x q n i m) :
    select y q n i m := by
  rcases h with u|⟨a,b,d,g,k,f,z,r,j⟩
  · exact .inl u
  exact .inr ⟨a,b,d,g,k,e.walkAt (by omega : g≤c) f,z,r,j⟩

variable {p : CTS.Program}

theorem Same.state (e : Same x y c) (l : m≤c) (h : State p x i q m) :
    State p y i q m := by
  induction h with
  | initial => exact .initial
  | step _ t z a f u ih =>
    have j := t.order
    have g := f.2.1
    exact .step (ih (by omega)) (e.triple (Nat.le_trans u l) t) z
      (e.selectAt (Nat.le_trans (Nat.le_of_lt g) l) a) (e.pass l f) u

theorem Same.report (e : Same x y c) (h : Report p x c) : Report p y c := by
  obtain ⟨i,q,n,b,s,g,t⟩ := h
  have := t.order
  exact ⟨i,q,n,b,s,e.state (by omega) g,e.triple (Nat.le_refl _) t⟩

theorem causal (p : CTS.Program) (e : ∀n,n≤c → ∃i,breaks x n i ∧ breaks y n i) :
    Report p x c ↔ Report p y c :=
  ⟨(fromDepths e).report,(fromDepths e).symm.report⟩

end Rule30.TrackChime.Frost.Flight.Online
