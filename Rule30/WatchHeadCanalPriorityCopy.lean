import Rule30.WatchHeadCanalPriorityDecision

/-! Move the mark to phase one of the very same table. The first
mark now occurs on a generated one after three original commands.
Which of two commands creates it is determined by the trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
open Common (copy)
open Compass.Pulse (Word)

def age (a : Bool) := if a then 3073 else 3
def total (a b : Bool) := if a then (if b then 27737 else 3289) else (if b then 3163 else 219)
def birth (a : Bool) := if a then 3073 else 3163
def payload (a : Bool) : Word := if a then [true] else []
def marked (a b : Bool) := Halts CTS.next Common.later.marked (source a b)

variable (n : Nat) (a b : Bool)

theorem generated :
    (∀ i<3, ¬Common.later.marked (iterateSource CTS.next (source a b) i)) ∧
    (iterateSource CTS.next (source a b) 3).tape=payload a++payload b ∧
    (Common.later.marked (iterateSource CTS.next (source a b) 3) ↔ a=true ∨ b=true) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl|rfl|rfl
    · exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
    · cases a <;> exact fun g => Bool.false_ne_true (Option.some.inj g.2)
    cases a <;> cases b <;> intro g <;> exact (by decide +kernel : _≠_) g.1
  · cases a <;> cases b <;> rfl
  cases a <;> cases b
  · exact iff_of_false (fun h => by have := h.2; contradiction) (by decide)
  all_goals exact ⟨fun _ => by decide,fun _ => ⟨rfl,rfl⟩⟩

theorem verdict : marked a b ↔ a=true ∨ b=true := by
  refine ⟨?_,fun h => ⟨3,(generated a b).2.2.mpr h⟩⟩
  intro g
  cases a
  · cases b
    · obtain ⟨i,e⟩ := g
      by_cases q : i<3
      · exact False.elim ((generated false false).1 i q e)
      have r (j : Nat) : (iterateSource CTS.next (source false false) (j+3)).tape=[] := by
        rw [Nat.add_comm,show 3+j=j+1+1+1 by omega,iterateSource,iterateSource,iterateSource]
        have z (s : CTS.Config copy) (l : s.tape=[]) (u : Nat) :
            (iterateSource CTS.next s u).tape=[] := by
          induction u generalizing s with
          | zero => exact l
          | succ u ih => rw [iterateSource,CTS.next,l];exact ih _ l
        exact z _ rfl j
      have f := e.2
      rw [show i=i-3+3 by omega,r] at f
      contradiction
    exact .inr rfl
  exact .inl rfl

theorem exact : Watched.alarm.eventually ((code n).row (tape a b)) ↔ marked a b := by
  rw [placed,decision,verdict]

theorem ranks :
    let c := sender n a b
    c.E+age a=launch 3 (false::b::payload a) ∧
    c.E+(age a+24)=launch 6 (b::payload a) ∧
    c.E+total a b=launch 9 (payload a++payload b) := by
  dsimp only
  rw [show (sender n a b).E=launch 0 (tape a b) from rfl]
  cases a <;> cases b <;> decide +kernel

theorem commands :
    let c := sender n a b
    let move := c.RawMove (Fast.shape copy)
    move (c.row 0) (age a) ∧
    move (c.row (age a)) 24 ∧
    move (c.row (age a+24)) (total a b-(age a+24)) ∧
    (age a+24)+(total a b-(age a+24))=total a b ∧
    (c.Mark 2 1 (c.row (total a b)) ↔ a=true ∨ b=true) := by
  intro c move
  obtain ⟨f,g,h⟩ := ranks n a b
  have e : c.State (iterateSource CTS.next (source a b) 3) (total a b) := by
    refine ⟨9,?_,?_⟩
    · cases a <;> cases b <;> rfl
    rw [(generated a b).2.1]
    exact h
  refine ⟨((firstHead n a b).2.2 _).mpr rfl,(c.rawMove (loaded n a b) f _).mpr rfl,
    (c.rawMove (loaded n a b) g _).mpr ?_,?_,
    (c.mark (p:=Common.later) e).symm.trans (generated a b).2.2⟩
  all_goals cases a <;> cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
