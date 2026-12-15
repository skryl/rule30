import Rule30.WatchHeadCanalCommonGuard

/-! For the three-phase reading the first marked head is the one
corrected in the diagnostic. For the two-phase reading this same
head is the unmarked command that generates the first marked one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common

def source (q : Plan.Target) (a : Bool) (i : Nat) :=
  iterateSource CTS.next (CTS.initial q.prog (tape a)) i
def marked (q : Plan.Target) (a : Bool) :=
  Halts CTS.next q.marked (CTS.initial q.prog (tape a))

variable (n : Nat) (a : Bool)

private theorem onZeros (q : Plan.Target) : ¬marked q false := by
  rintro ⟨i,g⟩
  have h (s : CTS.Config q.prog) (j : Nat) (e : true∉s.tape) :
      ¬q.marked (iterateSource CTS.next s j) := by
    induction j generalizing s with
    | zero => exact fun r => e (List.mem_of_mem_head? r.2)
    | succ j ih =>
      apply ih
      rw [CTS.next]
      split
      · exact e
      rename_i b v t
      simp [t] at e
      cases b <;> simp_all
  exact h _ i (by simp [CTS.initial,tape]) g

theorem mainMark : (∀ i<2, ¬main.marked (source main a i)) ∧
    (main.marked (source main a 2) ↔ a=true) := by
  constructor
  · intro i l
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · exact fun g => (by decide : (0:Nat)≠2) (congrArg Fin.val g.1)
    exact fun g => (by decide : (1:Nat)≠2) (congrArg Fin.val g.1)
  exact ⟨fun g => Option.some.inj g.2,fun h => ⟨rfl,congrArg some h⟩⟩

theorem nextMark : (∀ i<3, ¬later.marked (source later a i)) ∧
    (later.marked (source later a 3) ↔ a=true) := by
  constructor
  · intro i l
    have e : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases e with rfl|rfl|rfl
    · exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
    · exact fun g => Bool.false_ne_true (Option.some.inj g.2)
    cases a <;> intro g <;> exact (by decide +kernel : _≠_) g.1
  cases a
  · exact iff_of_false (fun e => onZeros later ⟨3,e⟩) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem activeExact : Watched.alarm.eventually ((code n).row (tape a)) ↔ marked main a := by
  rw [decision]
  cases a
  · exact iff_of_false (by decide) (onZeros main)
  exact ⟨fun _ => ⟨2,(mainMark true).2.mpr rfl⟩,fun _ => rfl⟩

theorem copyExact : Watched.alarm.eventually ((code n).row (tape a)) ↔ marked later a := by
  rw [decision]
  cases a
  · exact iff_of_false (by decide) (onZeros later)
  exact ⟨fun _ => ⟨3,(nextMark true).2.mpr rfl⟩,fun _ => rfl⟩

set_option maxRecDepth 3000 in
theorem write :
    let c := sender n true
    c.RawMove (Fast.shape copy) (c.row 27) 3136 ∧ c.P*(27+3136)=6326 ∧
    c.Mark 2 1 (c.row (27+3136)) ∧ Rightmost (c.row 3163) (c.row 2139) (c.tap 10) := by
  let c := sender n true
  have h : c.E=421 := by change launch 0 (tape true)=_;decide +kernel
  have g : c.State (source later true 3) (27+3136) := by
    refine ⟨9,by decide +kernel,?_⟩
    rw [h];decide +kernel
  exact ⟨((sender n true).rawMove (copyTable n true) (twoClocks n true).1.2.2 _).mpr rfl,
    by rw [show c.P=2 from rfl],(c.mark (p:=later) g).mp ((nextMark true).2.mpr rfl),
    c.contrast (j:=9) (w:=[]) (by rw [h];decide +kernel) (by rw [h];decide +kernel)⟩

theorem timing (h : 46≤n) :
    6326<505+129*n ∧ Watched.Control.First (board n true) (505+129*n) ∧
    (∀ i, ¬Watched.alarm.fires (run (board n false) i)) := by
  refine ⟨by omega,fires (first _ _),?_⟩
  intro i q
  exact absent (negative n) ⟨i,q⟩

theorem qualified :
    let c := sender n a
    (Watched.alarm.eventually ((code n).row (tape a)) ↔ c.Mark 3 2 (c.row 27)) ∧
    (∀ v, Watched.alarm.eventually (trial (run ((code n).row (tape a)) 54)
      (site n+92) v) ↔ v=false) := by
  refine ⟨(decision n a).trans (current n a).symm,?_⟩
  rw [placed]
  exact trialVerdict n a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Common
