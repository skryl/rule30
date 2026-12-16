import Rule30.CopperDuoSimulation

/-! The stationary pattern is exact for eventual queue exhaustion on all four
branches of this restricted family. Its first opportunity is length-dependent. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs snoc sizePairs)
open Pad (program first second)
open Equal (pin roof west)

open Queue.Binary (State parse Move)
variable (n : Nat) (a b : Bool)

theorem unbounded : n<repeats n ∧ n<count n ∧ n<Loop.span (setup n) := by
  have u (i : Nat) : i≤time n true true i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have l := increases n true true i (i+1) (by omega) (Or.inl (by simp [active]))
      omega
  have h := u (count n)
  rw [contactTime] at h
  unfold count repeats at *
  omega

theorem decision :
    let c := sender n a b
    let t := Loop.span (setup n)
    let x := encoding.row (input n a b)
    x (pin (setup n))=a ∧ x (pin (setup n)-2)=(!b) ∧
    c.tap (count n+1)+↑(travel n)=31 ∧
    run x t 31=a ∧ run x t 29=(!b) ∧
    (Reads c (c.row (epoch n)) ↔ active a b) ∧
    (detector.fires (run x (t+72)) ↔ active a b) ∧
    ∀ j<t+72, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  have p := initial (setup n) a b
  have h := received (setup n) a b
  refine ⟨p.1,p.2,address _ _ _,h.1,h.2,(firstRead n a b).2.2.2.1,?_,?_⟩
  · exact ⟨fun r => (response _ _ _).mp ⟨_,r⟩,fun r => (ringing _ _ _ r).1⟩
  intro j l r
  exact (ringing _ _ _ ((response _ _ _).mp ⟨_,r⟩)).2 j l r

theorem exactSignal :
    let x := encoding.row (input n a b)
    (detector.eventually x ↔ Halts CTS.next guarded (first (input n a b))) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (first (input n a b))) ∧
    (detector.eventually x ↔ active a b) := by
  have z := (simulation.correct (begins n a b)).symm
  obtain ⟨s,t⟩ := outcome n a b
  exact ⟨z,(z.trans t).trans s.symm,z.trans t⟩

theorem never (t : Nat) :
    ¬detector.fires (run (encoding.row (input n true true)) t) := by
  rw [installed]
  exact forever _ _

theorem diagnostic (u v : Bool) :
    let t := Loop.span (setup n)
    let y := retarget (run (encoding.row (input n a b)) t) u v
    (u≠a → ∀k w, ¬parse (sender n a b) 3 (fun j => y (j+↑(travel n))) k (a::w)=true) ∧
    ∀j≤72, detector.fires (run y j) ↔ j=72 ∧ active u v := by
  dsimp only
  rw [installed]
  refine ⟨?_,retrigger _ _ _ _ _⟩
  intro h
  rw [show u=(!a) by cases a <;> cases u <;> simp_all]
  exact erased n a b v

theorem eventualEmpty (h : active a b) :
    let c := sender n a b
    ∃i, count n<i ∧ live program (input n a b) i ∧
      CTS.halted (current n a b i) ∧
      parse c 3 (c.row (strobe n a b i)) i []=true := by
  obtain ⟨i,m⟩ := drained n a b h
  change CTS.halted (current n a b i) at m
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases p : ∃j<i, CTS.halted (current n a b j)
    · obtain ⟨j,l,g⟩ := p
      exact ih j l g
    have l : live program (input n a b) i := fun j e g => p ⟨j,e,g⟩
    have f : count n<i := by
      have z : ¬i<count n+1 := fun e => alive n a b i e m
      omega
    obtain ⟨_,e,v⟩ := Queue.Binary.reaches (c:=sender n a b) rfl l
    rw [show (Queue.Fast.raw program).length=3 by decide] at v
    exact ⟨i,f,l,m,(Queue.Binary.parsed _ e v ..).mpr ⟨rfl,Eq.symm m⟩⟩

end Rule30.Copper.Duo
