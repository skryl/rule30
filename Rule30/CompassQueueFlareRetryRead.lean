import Rule30.CompassQueueFlareRetrySignal

/-! The two visits use the very same phase and strobe rule.
The unmarked middle instruction supplies the only new letter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Fast (Clock fetchRaw)
open Focus.Path (state elapsed)
open CTS (initial next halted)
open Ruler (frame)

def middle (a : Bool) := if a then 1 else 3
def last (a b : Bool) := middle a+(if b then 392 else 24)
def child (b : Bool) := if b then [true] else []

variable (n : Nat) (a b : Bool)

theorem marks (i : Nat) : target.marked (state program (input a b) i) ↔
    (i=0 ∧ a=true) ∨ (i=2 ∧ b=true) := by
  by_cases e : 3≤i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [state,Focus.Path.plus]
    apply iff_of_false _ (by omega)
    have g : halted (state program (input a b) 3) := by cases a <;> cases b <;> rfl
    exact Queue.silent (p:=target) g j
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;>
    cases a <;> cases b <;> unfold Plan.Target.marked <;> decide

theorem report (i : Nat) : (clock n a b).RawReport [0,1] 0 i 0 ↔
    (i=0 ∧ a=true) ∨ (i=2 ∧ b=true) :=
  ((clock n a b).rawMarkedStep (p:=target) (loaded n a b)
    ((clock n a b).start (w:=input a b) rfl) i).symm.trans (marks a b i)

theorem observer : (∃ i,(clock n a b).RawReport [0,1] 0 i 0) ↔ (a || b)=true := by
  constructor
  · rintro ⟨i,h⟩
    rcases (report n a b i).mp h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  intro p
  rcases Bool.or_eq_true_iff.mp p with h|h
  · exact ⟨0,(report n a b 0).mpr (.inl ⟨rfl,h⟩)⟩
  exact ⟨2,(report n a b 2).mpr (.inr ⟨rfl,h⟩)⟩

theorem secondAge : (clock n a b).E+middle a=launch 3 [b] := by
  cases a <;> cases b <;> rfl

theorem finalAge : (clock n a b).E+last a b=launch 6 (child b) := by
  cases a <;> cases b <;> rfl

theorem firstTrial :
    let q := clock n a b
    q.parse (q.row 0) 0 [a,b]=true ∧
    (q.Mark 2 0 (q.row 0) ↔ a=true) ∧
    fetchRaw [0,1] (q.table 1 (q.row 0)) 0=[] ∧
    (∀ j,q.RawMove [0,1] (q.row 0) j ↔ j=middle a) := by
  let q := clock n a b
  have e : q.E+0=launch 0 [a,b] := rfl
  have f : q.table 1 (q.row 0)=[true] := q.rawRead (loaded n a b) 0
  refine ⟨(q.parsed e ..).mpr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · have h := report n a b 0
    change q.Mark 2 0 (q.row 0) ↔ _ at h
    simpa using h
  · rw [f];rfl
  cases a <;> cases b <;> exact q.rawMove (loaded n _ _) e

theorem write :
    let q := clock n a b
    q.parse (q.row (middle a)) 3 [b]=true ∧
    ¬q.Mark 2 0 (q.row (middle a)) ∧
    fetchRaw [0,1] (q.table 1 (q.row (middle a))) 3=[true] ∧
    (∀ j,q.RawMove [0,1] (q.row (middle a)) j ↔ j=if b then 392 else 24) ∧
    (state program (input a b) 2).tape=child b := by
  let q := clock n a b
  have e := secondAge n a b
  have f : q.table 1 (q.row (middle a))=[true] := q.rawRead (loaded n a b) _
  refine ⟨(q.parsed e ..).mpr ⟨rfl,rfl⟩,?_,?_,?_,?_⟩
  · rintro ⟨j,u,v,g⟩
    have p := ((q.parsed e ..).mp g).1
    subst j
    contradiction
  · rw [f];rfl
  · cases b <;> exact q.rawMove (loaded n _ _) e
  cases a <;> cases b <;> rfl

theorem secondTrial :
    let q := clock n a b
    q.parse (q.row (last a b)) 6 (child b)=true ∧
    (q.Mark 2 0 (q.row (last a b)) ↔ b=true) := by
  let q := clock n a b
  have e := finalAge n a b
  have v := (q.parsed e ..).mpr ⟨rfl,rfl⟩
  refine ⟨v,?_⟩
  constructor
  · rintro ⟨j,u,_,h⟩
    have z := ((q.parsed e ..).mp h).2
    cases b
    · contradiction
    rfl
  rintro rfl
  exact ⟨6,[],rfl,v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
