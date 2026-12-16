import Rule30.TrackTerminal

/-! Expose the actual data cells read by a Queue pop. A high head
consumes the raw answer 0. A low head consumes 10. An empty tape
consumes 11. Include all internal tests of the end search. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
set_option Elab.async false

def Probe (q : Panel) (x : Row) (j : Nat) (b : Option Bool) (t : Nat) (z : Word) :=
  q.touch x j ∧ ∃ a, q.First x (q.clear j) a ∧
    let y := q.after x a
    if y (q.tap (j+1)) then
      ∃ c, q.First y (q.clear (j+1)) c ∧ t=a+c ∧
        b=(if q.after y c (q.tap (j+2)) then none else some false) ∧
        z=[y (q.tap (j+1)),q.after y c (q.tap (j+2))]
    else t=a ∧ b=some true ∧ z=[y (q.tap (j+1))]

def Hear (v : View) (q : Panel) (x : Row) (j : Nat) (b : Option Bool) (t : Nat) (z : Word) :=
  q.Pop x j b t ∧ z=reply v b

variable {q : Panel} {x : Row} {j k t : Nat} {b : Option Bool} {v : View} {z : Word}

theorem raw : Hear .raw q x j b t z ↔ Probe q x j b t z := by
  constructor
  · rintro ⟨⟨h,a,f,g⟩,rfl⟩
    refine ⟨h,a,f,?_⟩
    dsimp only at g ⊢
    split at g
    · rename_i e
      rw [if_pos e]
      obtain ⟨c,u,rfl,rfl⟩ := g
      refine ⟨c,u,rfl,rfl,?_⟩
      rw [e]
      cases q.after _ _ _ <;> rfl
    rename_i e
    rw [if_neg e,g.1,g.2,Bool.eq_false_iff.mpr e]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨h,a,f,g⟩
  dsimp only at g
  split at g
  · rename_i e
    obtain ⟨c,u,rfl,rfl,rfl⟩ := g
    refine ⟨⟨h,a,f,?_⟩,?_⟩
    · dsimp only
      rw [if_pos e]
      exact ⟨c,u,rfl,rfl⟩
    rw [e]
    cases q.after _ _ _ <;> rfl
  rename_i e
  obtain ⟨rfl,rfl,rfl⟩ := g
  refine ⟨⟨h,t,f,?_⟩,?_⟩
  · dsimp only
    rw [if_neg e]
    exact ⟨rfl,rfl⟩
  rw [Bool.eq_false_iff.mpr e]
  rfl

theorem flag : Hear .empty q x j b t z ↔ q.Pop x j b t ∧ z=[b.isNone] := by
  cases b <;> rfl

inductive Traverse (v : View) (q : Panel) : Row → Nat → Nat → Word → Prop
  | stop {x j t z} : Hear v q x j none t z → Traverse v q x j t z
  | more {x j b t k u z y} : Hear v q x j (some b) t z →
      Traverse v q (q.after x t) k u y → Traverse v q x k (t+u) (z++y)

theorem traverse (w : Word) :
    Traverse v q (q.deck j w) k t z ↔
      q.Search (q.deck j w) k t ∧ z=digits v w++mark v := by
  induction w generalizing j t z with
  | nil =>
    constructor
    · intro h
      cases h with
      | stop a => exact ⟨.stop a.1,a.2⟩
      | more a _ =>
        have := (q.uniquePop a.1 (q.endMark j)).2.1
        contradiction
    rintro ⟨h,rfl⟩
    cases h with
    | stop a => exact .stop ⟨a,rfl⟩
    | more a _ =>
      have := (q.uniquePop a (q.endMark j)).2.1
      contradiction
  | cons b w ih =>
    have s := q.symbol j b w
    have a : digits v (b::w)++mark v=digit v b++(digits v w++mark v) := by
      rw [digits,List.flatMap_cons,List.append_assoc];rfl
    rw [a]
    constructor
    · intro h
      cases h with
      | stop f =>
        have := (q.uniquePop f.1 s).2.1
        contradiction
      | more f d =>
        obtain ⟨rfl,eq,rfl⟩ := q.uniquePop f.1 s
        cases eq
        rw [q.advance] at d
        obtain ⟨u,rfl⟩ := ih.mp d
        rw [←q.advance _ b w] at u
        exact ⟨.more f.1 u,by rw [f.2];rfl⟩
    rintro ⟨h,rfl⟩
    cases h with
    | stop f =>
      have := (q.uniquePop f s).2.1
      contradiction
    | more f d =>
      obtain ⟨rfl,eq,rfl⟩ := q.uniquePop f s
      cases eq
      refine .more ⟨f,rfl⟩ ?_
      rw [q.advance] at d ⊢
      exact ih.mpr ⟨d,rfl⟩

end Rule30.TrackTerminal
