import Rule30.CompassBellCrestSeriesRead

/-!
The local alarm advances by 400 ordinary ticks per physical
comparison. The number of comparisons in a pass can vary with
the actual frame. This clock is independent of the decoder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
open Pulse (Word)
open Plan (Target)
open Aligned (frame Before First)
open Watched (alarm)

variable {p : Target} (a : Series p)

def Rel (s : p.Frame) (x : Row) :=
  ∃ w d,Before p (p.start w) d ∧ s=frame p (p.start w) d ∧ x=a.scene w d

def ticks (s : p.Frame) := 400*a.width s

theorem moved {w : Word} {d : Nat} (h : Before p (p.start w) d) :
    400*a.elapsed w (d+1)=400*a.elapsed w d+a.ticks (frame p (p.start w) d) := by
  rw [next,Nat.mul_add,a.aligned _ _ h,ticks]

theorem now {w : Word} {d : Nat} (h : First p (p.start w) d) :
    ∃ j≤a.ticks (frame p (p.start w) d),alarm.fires (run (a.scene w d) j) := by
  obtain ⟨i,l,r,g⟩ := a.interval h
  have z := a.moved h.1
  refine ⟨400*i+301-400*a.elapsed w d,by omega,?_⟩
  rw [scene,Dial.scene,←run_add,Nat.add_sub_of_le (by omega),←Dial.encoded]
  exact g.1

def construction {f : Word → Nat → p.Frame} (g : Correct f) :
    p.Construction (id : Word → Word) where
  enc := a.code
  det := alarm
  Rel := a.Rel
  init w := ⟨w,0,fun _ l => by omega,rfl,Dial.encoded _ _⟩
  read := a.read f
  complete := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩
    exact ⟨_,a.complete g h (Nat.le_refl _)⟩
  sound := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ R v e
    rcases a.sound g h R with b|b
    · exact Option.some.inj (e.symm.trans b)
    rw [b] at e;contradiction
  ticks := a.ticks
  positive s := by have := a.positive s;unfold ticks;omega
  hit := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ m
    exact a.now ⟨h,m⟩
  advance := by
    rintro _ _ ⟨w,d,h,rfl,rfl⟩ m
    have e := h.next m
    refine ⟨⟨w,d+1,e,(Aligned.more ..).symm,?_⟩,?_⟩
    · rw [scene,scene,Dial.scene,Dial.scene,←run_add,a.moved h]
    intro j l
    rw [scene,Dial.scene,←run_add,←Dial.encoded]
    exact a.clear e (by rw [a.moved h];omega)

theorem exact {f : Word → Nat → p.Frame} (g : Correct f) (w : Word) :
    alarm.eventually (a.code.row w) ↔ Halts CTS.next p.marked (CTS.initial p.prog w) :=
  ((a.construction g).correct w).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Series
