import Rule30.CompassBellApertureSevenShoreTrace

/-!
Every binary frame carries all live bits of both sides, with the
alternating exterior and the blank exterior implicit. The equality
holds before and after every report on an arbitrary input window.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Well (scanner)

def Schedule (s : Row) (d m k : Nat) (h r : Nat → Nat) :=
  h 0=0 ∧ (∀ t,Frame s d m k t (h t)) ∧
    ∀ t,Span s d m k t (h t) (h (t+1)) (r t)

variable {s : Row} {d m k : Nat} {h r : Nat → Nat}

theorem Window.everyTick (u : Window s d m) (p : m≤2^k) :
    ∃ h r,Schedule s d m k h r := by
  let state (t : Nat) := {i // Frame s d m k t i}
  let start : state 0 := ⟨0,rfl⟩
  have f (t : Nat) (a : state t) : ∃ z : state (t+1),∃ r,Span s d m k t a.val z.val r := by
    obtain ⟨j,r,e⟩ := a.property.scan u p
    exact ⟨⟨j,e.2.2.1⟩,r,e⟩
  let path := Nat.rec (motive:=state) start (fun t a => Classical.choose (f t a))
  have g (t : Nat) : ∃ r,Span s d m k t (path t).val (path (t+1)).val r :=
    Classical.choose_spec (f t (path t))
  exact ⟨fun t => (path t).val,fun t => Classical.choose (g t),
    congrArg (fun y : state 0 => y.val) (show path 0=start by rfl),fun t => (path t).property,
    fun t => Classical.choose_spec (g t)⟩

theorem Schedule.span (z : Schedule s d m k h r) (i : Nat) :
    ∃ t,h t≤i ∧ i<h (t+1) := by
  induction i with
  | zero =>
    obtain ⟨f,g,_⟩ := z.2.2 0
    exact ⟨0,by rw [z.1];omega,by omega⟩
  | succ i ih =>
    obtain ⟨t,f,g⟩ := ih
    by_cases u : i+1<h (t+1)
    · exact ⟨t,by omega,u⟩
    obtain ⟨q,v,_⟩ := z.2.2 (t+1)
    exact ⟨t+1,by omega,by omega⟩

theorem Schedule.order (z : Schedule s d m k h r) (t v : Nat) (p : t<v) : r t<r v := by
  induction v with
  | zero => omega
  | succ v ih =>
    have a := (z.2.2 v).2.1
    have b := (z.2.2 (v+1)).1
    by_cases e : t=v
    · subst t;exact Nat.lt_of_lt_of_le a b
    exact Nat.lt_trans (ih (by omega)) (Nat.lt_of_lt_of_le a b)

theorem Schedule.hits (z : Schedule s d m k h r) (i : Nat) :
    (scanner machine).Mark (trace s d m k i) ↔ ∃ t,i=r t ∧ detector.fires (run s t) := by
  constructor
  · intro l
    obtain ⟨t,a,b⟩ := z.span i
    exact ⟨t,((z.2.2 t).2.2.2.2 i a b).mp l⟩
  rintro ⟨t,rfl,v⟩
  obtain ⟨a,b,_,_,u⟩ := z.2.2 t
  exact (u _ a b).mpr ⟨rfl,v⟩

theorem Window.correspondence (u : Window s d m) (p : m≤2^k) :
    Halts CTS.next (scanner machine).Mark (Stable machine s d m k) ↔
      detector.eventually s := by
  obtain ⟨h,r,v⟩ := u.everyTick p
  constructor
  · rintro ⟨i,l⟩
    obtain ⟨t,e,a⟩ := (v.hits i).mp l
    exact ⟨t,a⟩
  rintro ⟨t,a⟩
  exact ⟨_,(v.hits _).mpr ⟨t,rfl,a⟩⟩

end Rule30.Watched.Control.Seven.Edge.Shore
