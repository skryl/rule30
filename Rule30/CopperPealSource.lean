import Rule30.CopperPealStation

/-! Three supplied opening bits suffice for perpetual regeneration. Loading any authentic triple is sound. The interface still needs the moving reader to deliver the three values. -/
namespace Rule30.Copper.Peal
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

open Track.Latch (Emitter read report Alarm Fair)
def board (d : Nat → Bool) (j : Nat) (e : Row) := seed (d j) (d (j+10)) (d (j+20)) e

theorem exactAt (d : Nat → Bool) (j : Nat) (e : Row) (t : Nat) :
    fires (board d j e) t ↔ Alarm d j ∧ ∃n,t=date n := by
  rw [board,signal,Alarm]
  simp only [and_assoc]

theorem recurring (d : Nat → Bool) (j : Nat) (e : Row) :
    (∃t,fires (board d j e) t) ↔ ∀n,fires (board d j e) (date n) := by
  constructor
  · rintro ⟨t,h⟩ n
    exact (exactAt _ _ _ _).mpr ⟨((exactAt _ _ _ _).mp h).1,n,rfl⟩
  exact fun h => ⟨_,h 0⟩

variable {P v : Word} {H : Prop}
def bank (P v : Word) (retry : Nat → Nat) (keep : Nat → Bool) :=
  board (report (read P v retry) keep)

theorem excludes (h : Emitter P v H) (retry : Nat → Nat) (keep : Nat → Bool)
    (j : Nat) (e : Row) (t : Nat) :
    fires (bank P v retry keep j e) t → H :=
  fun b => h.no_false retry keep j ((exactAt _ _ _ _).mp b).1

theorem late (h : Emitter P v H) (retry : Nat → Nat) (keep : Nat → Bool)
    (fair : Fair keep) (e : Row) (l : Nat) :
    (∃j,l≤j ∧ ∀n,fires (bank P v retry keep j e) (date n)) ↔ H := by
  rw [←h.missed retry keep fair l]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor
  · intro z
    exact ((exactAt _ _ _ _).mp (z 0)).1
  exact fun z n => (exactAt _ _ _ _).mpr ⟨z,n,rfl⟩

theorem follow (h : Emitter P v H) (hp : H) :
    ∃j,∀ retry n e i,
      run (board (read P v retry) (j+40*n) e) (contact i) 0=read P v retry (j+40*n+i) ∧
      (∀t,fires (board (read P v retry) (j+40*n) e) t ↔ ∃m,t=date m) := by
  obtain ⟨j,u⟩ := h.arrival.mpr hp
  refine ⟨j,fun r n e i => ?_⟩
  have g := (u r (40*n)).2.mpr (by omega)
  obtain ⟨a,b,c⟩ := g
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [board,head,a,b,c,Nat.add_assoc,(u r _).1]
    simp [slots,show (40*n+i)%40=i%40 by omega]
  intro t
  rw [board,signal,a,b,c]
  simp

theorem fixed {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (retry : Nat → Nat) (keep : Nat → Bool) (fair : Fair keep) (e : Row) (l : Nat) :
    (∃j,l≤j ∧ ∀m,fires (bank Track.Latch.Fixed.P (Track.Latch.Fixed.word p s)
      retry keep j e) (date m)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  late (Track.Latch.Fixed.correct p s) _ _ fair e l

end Rule30.Copper.Peal
