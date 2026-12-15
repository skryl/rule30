import Rule30.WatchHeadCanalWireContact
import Rule30.WatchHeadCanalWireHigh
import Rule30.WatchHeadCanalWireLow

/-! Three independently writable cells. A stationary pair reports
the phase-two mark of the physical program on the physical input.
The single mark, when present, is entirely generated. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire

variable (n : Nat) (p a b : Bool)

theorem timing :
    if p && a then Watched.Control.First (place n p a b) (stamp n b)
    else ¬Watched.alarm.eventually (place n p a b) := by
  cases p <;> cases a <;> cases b
  · exact quietZero n
  · exact quietOne n
  · exact blankLate n
  · exact blankEarly n
  · exact coldZero n
  · exact coldOne n
  · exact long n
  exact short n

theorem works :
    let x := (encode n).row [p,a,b]
    let c := sender n p a b
    x=c.x ∧ c.Loaded (prog p) ∧
    (Watched.alarm.eventually x ↔ Halts CTS.next (goal p).marked (source p a b)) ∧
    (Watched.alarm.eventually x ↔ ∃ k, c.RawReport [1,0,0] 2 k 0) := by
  have h : Watched.alarm.eventually (place n p a b) ↔ marked p a b := by
    have v := timing n p a b
    rw [answer]
    split at v
    · rename_i e
      exact iff_of_true ⟨_,v.1⟩ (Bool.and_eq_true _ _ |>.mp e)
    rename_i e
    exact iff_of_false v (fun g => e ((Bool.and_eq_true _ _).mpr g))
  have u : Watched.alarm.eventually ((encode n).row [p,a,b]) ↔ marked p a b := by
    rw [installed]
    exact h
  exact ⟨installed n p a b,loaded n p a b,u,u.trans (observed n p a b)⟩

theorem positive :
    let c := sender n true true b
    let s := source true true b
    let t := last true b
    (CTS.next s).tape=[b,true] ∧ (iterateSource CTS.next s 2).tape=[true] ∧
    Age.Run (prog true) c 0 2 t ∧ c.State (iterateSource CTS.next s 2) t ∧
    c.RawReport [1,0,0] 2 2 0 ∧ c.Mark 3 2 (c.row t) ∧
    run c.x (8*t) (c.tap 7+↑(8*t:Nat))=true ∧
    Watched.Control.First c.x (stamp n b) ∧
    ¬Watched.alarm.eventually (Fork.cut c 1 0) ∧
    ¬Watched.alarm.eventually (Fork.cut c 7 3080) ∧
    ¬Watched.alarm.eventually (Fork.cut c 7 (8*t)) := by
  intro c s t
  obtain ⟨f,g,_⟩ := fields true true b
  obtain ⟨v,r,_,w,y⟩ := veto n b
  have h := (arrival n true true b).2
  refine ⟨f,g,h,h.endState (c.start (p:=prog true) (w:=[true,b]) rfl),
    (reports n true true b 2).mpr ⟨rfl,rfl,rfl⟩,v,r,timing n true true b,?_,y,w⟩
  unfold c
  rw [Fork.cut,(literals n true true b).1,actual,Int.natCast_zero,Int.add_zero,run,
    (pins n true true b).2.1]
  exact timing n true false b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
