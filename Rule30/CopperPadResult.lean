import Rule30.CopperPadSim

/-! Contact, physical detector, and source outcome for one fixed
program and the input family 1 b 0^(104+2n). -/
namespace Rule30.Copper.Pad
open Rotor.Front.Pair.Compass
open Queue.Binary (Move Mark State parse)

variable (n : Nat) (b : Bool)

theorem contact :
    let q := sender n b
    (∀ d,Move q [2,1] (q.row 0) d ↔ d=date n) ∧
    State q (current n b 1) (date n) ∧
    parse q 3 (q.row (date n)) 1 (tape n b)=true ∧
    (Mark q [2,1] 1 (q.row (date n)) ↔ b=true) ∧
    q.tap 2+↑(date n)=31 ∧ q.x (q.tap 2)=b ∧ q.row (date n) (q.tap 2)=(!b) := by
  obtain ⟨_,_,k,_,m,h,_⟩ := launch (n:=n) (b:=b) (i:=0) (Or.inr (by decide))
  have t : time n b 1=date n := timing n b
  rw [t,initialTime,Nat.zero_add] at h
  subst k
  rw [initialTime] at m
  have a := launch (n:=n) (b:=b) (i:=1) (Or.inr (by decide))
  dsimp only at a ⊢
  rw [t] at a
  refine ⟨m,a.1,?_,?_,?_,?_,?_⟩
  · have f := a.2.1
    rw [generated] at f
    exact f
  · exact (Queue.Binary.marked _ (p:=target) a.1).symm.trans (atHead n b)
  · rw [tap,pin];omega
  · rw [tap]
    change start n b (pin n)=_
    rw [start,if_pos rfl]
  rw [tap]
  change Ruler.frame (start n b) (1*date n) (pin n)=_
  rw [Nat.one_mul,Ruler.frame,pin,Int.sub_add_cancel,signal]

theorem exactSignal :
    let x := encoding.row (input n b)
    (detector.eventually x ↔ Halts CTS.next target.marked (first (input n b))) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (first (input n b))) ∧
    (detector.eventually x ↔ b=true) := by
  have z := (simulation.correct (begins n b)).symm
  obtain ⟨s,t⟩ := outcome n b
  exact ⟨z,(z.trans t).trans s.symm,z.trans t⟩

theorem firstReport :
    let x := encoding.row (input n true)
    detector.fires (run x (report n)) ∧
    ∀ t<report n, ¬detector.fires (run x t) := by
  dsimp only
  rw [installed]
  exact ⟨(detects _).mpr (ringing n).1,fun t l h => (ringing n).2 t l ((detects _).mp h)⟩

theorem never (t : Nat) :
    ¬detector.fires (run (encoding.row (input n false)) t) := by
  rw [installed,detects]
  exact silent n t

end Rule30.Copper.Pad
