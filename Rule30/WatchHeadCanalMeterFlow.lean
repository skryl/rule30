import Rule30.WatchHeadCanalMeterCheck

/-! Convert the protected prefixes to actual physical readouts. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

def At (x : Row) (d t : Nat) :=
  Lower x (-41) (shift d+t) ∧ (stage d t).holds x (-41)

variable {x : Row} {d t : Nat} {b : Bool}

theorem At.flow (a : At x d 0) (v : d<4) (l : t≤duration d) :
    At (run x t) d t := by
  induction t with
  | zero => exact a
  | succ i ih =>
    have h := ih (by omega)
    exact (Stage.advance h.1 h.2 (shiftCheck ⟨d,v⟩ ⟨i,l⟩)).2

theorem At.clock (a : At x d t) (v : d<4) (l : t≤duration d) :
    x (-26)=(if d=2 ∧ t=54 then false else beat (onset d+t)) := by
  obtain ⟨j,e,r⟩ := a.2
  obtain ⟨m,c⟩ := clockCheck ⟨d,v⟩ ⟨t,Nat.lt_succ_of_le l⟩
  exact (r 14 m).symm.trans (c j e)

private theorem west (a : Lower x 0 12) : Has x (-40) 41 0x1964b51329c := by
  have p : ∀i : Fin 41,
      (0x1964b51329c:Nat).testBit i.val=ground 12 (40-i.val) := by decide +kernel
  intro i l
  rw [show (-40:Int)+↑i=0-↑(40-i:Nat) by omega,a]
  exact p ⟨i,l⟩

def Low (x : Row) := Lower x 0 12 ∧ Has x 1 6 0x23

theorem Ready.low (a : Ready x false) : Low x :=
  ⟨a.1,fun i l => a.2 i (by omega)⟩

theorem Low.begin (a : Low x) : At x (writeTag false) 0 :=
  ⟨a.1.west.phase (by decide),35,by decide,(west a.1).append (m:=6) a.2⟩

theorem Ready.begin (a : Ready x b) : At x (writeTag b) 0 := by
  cases b
  · exact a.low.begin
  exact ⟨a.1.west.phase (by decide),25,by decide,(west a.1).append (m:=7) a.2⟩

theorem Stored.begin (a : Stored x b) : At x (readTag b) 0 := by
  cases b
  · exact ⟨a.1,15,by decide,a.2⟩
  exact ⟨a.1,47,by decide,a.2⟩

theorem At.written (h : At x (writeTag b) 19) : Stored x b := by
  obtain ⟨i,e,r⟩ := h.2
  obtain ⟨p,v⟩ := writeCheck b
  refine ⟨h.1.phase (by cases b <;> decide),?_⟩
  intro j l
  rw [←v i e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact r _ (by omega)

theorem At.write (a : At x (writeTag b) 0) : Stored (run x 19) b :=
  (a.flow (by cases b <;> decide) (by cases b <;> decide)).written

theorem Ready.write (a : Ready x b) : Stored (run x 19) b := a.begin.write

theorem Low.write (a : Low x) : Stored (run x 19) false := a.begin.write

theorem At.read (h : At x (readTag b) 7) : Single x b := by
  obtain ⟨i,e,r⟩ := h.2
  obtain ⟨p,v⟩ := readCheck b
  obtain ⟨f,g,k⟩ := v i e
  have o : x (-13)=true := (r 27 (by omega)).symm.trans f
  have s : x (-12)=false := (r 28 (by omega)).symm.trans g
  have n : x (-7)=b := (r 33 p).symm.trans k
  simp [Single,tape,bits,wait,o,s,n]

theorem Stored.read (a : Stored x b) : Single (run x 7) b :=
  (a.begin.flow (by cases b <;> decide) (by cases b <;> decide)).read

theorem At.empty (h : At x (readTag false) 26) : tape x=[] := by
  obtain ⟨i,e,r⟩ := h.2
  have o : x (-13)=false := (r 27 drops.1).symm.trans (drops.2 _ e)
  simp [tape,bits,o]

theorem Stored.empty (a : Stored x false) : tape (run x 26)=[] :=
  (a.begin.flow (by decide) (by decide)).empty

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
