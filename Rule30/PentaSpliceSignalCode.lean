import Rule30.PentaSpliceSignalParse

/-! One fixed pair of exterior backgrounds. Changing the
initial register only changes a single site of the row. -/
namespace Rule30.Penta.Splice.Signal
open Rule30.Two.Feedback.Five (packet)
open Rotor.Front.Pair.Compass.Queue.Flare
open Chime (Source)
set_option Elab.async false

theorem encoded (u : Source) (d : Bool) : code.row (word u d)=row u d := by
  funext i
  rw [Encoding.row,data,show code.start (word u d)=13 by rfl]
  split
  · next l =>
    rw [exterior u d i l]
    simp only [code,Bell.west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  dsimp only [payload]
  split
  · next l =>
    rw [List.get_eq_getElem,List.getElem_ofFn]
    congr 1;dsimp only;omega
  next l =>
    rw [List.length_ofFn] at l
    rw [finite u d i (by unfold length at l;omega)]
    change Bell.blank.read _=false
    have q : ∀n,Bell.blank.read n=false := by intro n;simp [Bell.blank,Period.read]
    exact q _

theorem register (u : Source) (d : Bool) (i : Int) :
    row u d i=if i=7+spot u 0 then d else row u false i := by
  have eq : i=7+spot u 0 ↔ i-spot u 0=7 := by omega
  simp only [row,eq]
  generalize i-spot u 0=j
  by_cases l : 0≤j ∧ j<8
  · obtain ⟨k,g,rfl⟩ : ∃k : Nat,k<8 ∧ j=↑k := ⟨j.toNat,by omega,by omega⟩
    rw [if_neg (by omega),if_pos (by omega)]
    have h : ∀d : Bool,∀k : Fin 8,(packet (state d)).testBit k.val=
        if k.val=7 then d else (packet (state false)).testBit k.val := by decide +kernel
    simp only [if_neg (by omega : ¬(k:Int)<0),if_pos (by omega : (k:Int)<8)]
    simpa [show (k:Int)=7 ↔ k=7 by omega] using h d ⟨k,g⟩
  rw [if_neg (by omega : j≠7)]
  by_cases e : j<0
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e,if_neg (by omega),if_neg (by omega)]

theorem compiled (u : Source) (d : Bool) :
    let x := code.row (word u d)
    (Column.detects x ↔ Halts CTS.next CTS.halted (u.start d)) ∧
    (∀t,Column.Heartbeat.breaks x t ↔ Halts CTS.next CTS.halted (u.start d) ∧ due u=t) ∧
    (∀i,i≤2*u.r → (run x (195*i) (spot u i+3)=true ↔ CTS.halted (u.atStep d (2*i)))) ∧
    (∀i,i<2*u.r → u.Clear d i →
      (u.atStep d (2*i)).tape.head?=some (run x (195*i) (spot u i+7)) ∧
      (u.atStep d (2*i+1)).tape.head?=some (run x (195*i+1) (spot u i+6)) ∧
      (run x (195*i+195) (spot u i-84)=true ↔
        u.test (mode u i,run x (195*i+13) (spot u i-4))=true)) := by
  rw [encoded]
  refine ⟨detects u d,stationary u d,flag u d,?_⟩
  intro i l h
  have e := heads h (Nat.le_of_lt l)
  exact ⟨e.1,e.2,(trace h l).2.2.2.2⟩

end Rule30.Penta.Splice.Signal
