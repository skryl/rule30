import Rule30.TagRelayLoopRun

/-! The same fixed detector checks both kinds of generated head at
arbitrarily late visits. No earlier window, even one straddling the
one-cell intervention, can match. -/
namespace Rule30.TagRelay.Loop

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape)
open HiddenTile.Ivy.Fifo (table line)

def hits (n : Nat) (b : Bool) (t : Nat) :=
  ∃k,empty n b≤k ∧ t=anchor k
def losses (n : Nat) (b : Bool) (t : Nat) :=
  ∃k,empty n b≤k ∧ t=mark k

variable {x : Row} {n t : Nat} {b : Bool}

theorem Ready.clock (h : Ready x) (t : Nat) : run x t sensor=rhythm code t := by
  have z : Queue.Loaded x schedule [true] := h
  exact Decidable.byContradiction fun v => running _ ((z.seen fits t).mp v).2

theorem Ready.live (h : Ready x) (t : Nat) :
    run x (t+486759) sensor=run x t sensor := by
  rw [h.clock,h.clock]
  exact rhythm.cycle repeats t

theorem Ready.quiet (h : Ready x) (t : Nat) : ¬found x t := by
  have g : Queue.Loaded x schedule [true] := h
  intro w
  obtain ⟨k,_,b⟩ := (g.vertical fits t).mp w
  exact running k b

theorem Ready.column (h : Ready x) (n : Nat) (b : Bool) (t : Nat) :
    edited x n b t sensor≠run x t sensor ↔ losses n b t := by
  by_cases u : t≤restart n b
  · rw [h.pre n b u]
    refine ⟨fun z => False.elim (z rfl),?_⟩
    rintro ⟨k,l,e⟩
    unfold empty at l
    unfold restart tick period at u
    unfold mark period at e
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge u)
  rw [h.clock,show rhythm code (restart n b+v)=_ from tailRhythm (beginTurn n b) v,
    later,(h.resume n b).trace,tailState,continuation,erased]
  unfold losses empty restart tick mark period
  constructor
  · rintro ⟨e,l⟩
    exact ⟨beginTurn n b+v/69537,by omega,by omega⟩
  rintro ⟨k,l,e⟩
  exact ⟨by omega,by omega⟩

private theorem convert (n : Nat) (b : Bool) (v : Nat) :
    (∃k,v=anchor k ∧ states b k=4) ↔ hits n b (restart n b+v) := by
  unfold hits empty restart tick anchor period
  constructor
  · rintro ⟨k,e,g⟩
    exact ⟨beginTurn n b+k,by have := (erased _ _).mp g;omega,by omega⟩
  rintro ⟨k,l,e⟩
  exact ⟨k-beginTurn n b,by omega,(erased _ _).mpr (by omega)⟩

theorem Ready.vertical (h : Ready x) (n : Nat) (b : Bool) (t : Nat) :
    heard (edited x n b) t ↔ hits n b t := by
  by_cases u : t<restart n b
  · constructor
    · intro g
      apply False.elim
      apply h.quiet t
      intro j l
      have e : edited x n b (t+j) sensor=run x (t+j) sensor := by
        apply Decidable.byContradiction
        intro d
        obtain ⟨k,a,v⟩ := (h.column n b _).mp d
        have z : 0<lag b := by cases b <;> decide
        unfold empty at a
        unfold restart tick period at u
        unfold mark period at v
        omega
      rw [←e];exact g _ l
    rintro ⟨k,a,v⟩
    unfold empty at a
    unfold restart tick period at u
    unfold anchor period at v
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  have e : heard (edited x n b) (restart n b+v) ↔ found (edited x n b (restart n b)) v := by
    simp only [heard,found,Nat.add_assoc,later]
  rw [e,(h.resume n b).decode,←convert]
  simp only [tailState,continuation]

theorem Ready.spatial (h : Ready x) (n : Nat) (b : Bool) (t : Nat) :
    detector.fires (edited x n b t) ↔ hits n b t := by
  constructor
  · intro g
    by_cases u : t<cut n b
    · rw [edited,if_pos u] at g
      exact False.elim (h.quiet t (confirmed g))
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
    rw [after] at g
    apply (h.vertical n b _).mp
    intro j l
    rw [Nat.add_assoc,after]
    exact confirmed g j l
  intro g
  have a : restart n b≤t := by
    obtain ⟨k,a,v⟩ := g
    unfold empty at a
    unfold restart tick anchor period at *
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [later,(h.resume n b).detect]
  simpa only [tailState,continuation] using (convert n b v).mpr g

theorem Ready.first (h : Ready x) (n : Nat) (b : Bool) :
    (∀t,t<anchor (empty n b) → ¬detector.fires (edited x n b t)) ∧
    detector.fires (edited x n b (anchor (empty n b))) ∧
    (∀t,t<mark (empty n b) → edited x n b t sensor=run x t sensor) ∧
    run x (mark (empty n b)) sensor=true ∧ edited x n b (mark (empty n b)) sensor=false := by
  have e : run x (mark (empty n b)) sensor=true := (h.clock _).trans (rhythm.high _ _)
  have z := (h.column n b _).mpr ⟨empty n b,Nat.le_refl _,rfl⟩
  rw [e] at z
  refine ⟨?_,(h.spatial n b _).mpr ⟨_,Nat.le_refl _,rfl⟩,?_,e,Bool.eq_false_iff.mpr z⟩
  · intro t u g
    obtain ⟨j,l,a⟩ := (h.spatial n b t).mp g
    unfold anchor period at *
    omega
  intro t u
  apply Decidable.byContradiction
  intro g
  obtain ⟨j,l,a⟩ := (h.column n b t).mp g
  unfold mark period at *
  omega

theorem experiment :
    ∃e : Encoding,
    let x := e.row [true]
    Ready x ∧ (∀t,run x (t+486759) sensor=run x t sensor) ∧ ¬detector.eventually x ∧
    ∀n b,
      line schedule [true] (exit n b-1)=[true] ∧ table schedule (exit n b-1)=[b,true] ∧
      table schedule (exit n b)=[true] ∧
      run x (cut n b) 4=(!b) ∧ edited x n b (cut n b) 4=b ∧
      (∀i,edited x n b (cut n b) i≠run x (cut n b) i ↔ i=4) ∧
      run x (restart n b) 6=b ∧ edited x n b (restart n b) 6=(!b) ∧
      (∀j,Aligned (edited x n b (tick (beginTurn n b+j))) code (beginTurn n b+j) (states b j)) ∧
      empty n b=7*n+(if b then 3 else 10) ∧
      (∀t,edited x n b t sensor≠run x t sensor ↔ losses n b t) ∧
      (∀t,detector.fires (edited x n b t) ↔ hits n b t) ∧
      (∀t,heard (edited x n b) t ↔ hits n b t) := by
  obtain ⟨e,a⟩ := Queue.installation schedule
  have g : Ready (e.row [true]) := a [true]
  refine ⟨e,g,g.live,?_,?_⟩
  · rintro ⟨t,l⟩;exact g.quiet t (confirmed l)
  intro n b
  obtain ⟨p,q,_,_,m,z,v,_,_,_,_,u⟩ := g.pop n b
  exact ⟨p,q,m,z,v,change _ _ _,u.1,u.2,g.follow n b,amount n b,
    g.column n b,g.spatial n b,g.vertical n b⟩

end Rule30.TagRelay.Loop
