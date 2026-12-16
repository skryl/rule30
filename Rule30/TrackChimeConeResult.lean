import Rule30.TrackChimeConeTime

/-! For the fixed five-phase interpreter, the first loss events
at each commanded pair of stations are spacelike exactly on exhaustion.
The dates and locations of those stations are still external. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word line)
open Short (station Choices)
set_option Elab.async false
set_option maxHeartbeats 1500000

structure Event where
  tick : Nat
  site : Int

def gap (a b : Event) : Int := b.site-a.site-(↑b.tick-↑a.tick)

variable (p : CTS.Program) (w : Word) (x : Row) (c : Choices)

def firstEvent (i : Nat) : Event :=
  ⟨left p w x c i+here p w x c i,station (left p w x c i)⟩
def secondEvent (i : Nat) : Event :=
  ⟨right p w x c i+there p w x c i,station (right p w x c i)⟩
def separation (i : Nat) := gap (firstEvent p w x c i) (secondEvent p w x c i)

theorem relative (i : Nat) : separation p w x c i=
    (here p w x c i:Int)-↑(there p w x c i) := by
  unfold separation gap firstEvent secondEvent station
  dsimp only
  omega

theorem ordered (i : Nat) :
    (firstEvent p w (row p w) c i).site<(secondEvent p w (row p w) c i).site ∧
    (firstEvent p w (row p w) c i).tick<(secondEvent p w (row p w) c i).tick := by
  have e := events p w c i
  have z := windows p w (row p w) c i
  unfold firstEvent secondEvent station here there
  dsimp only
  rw [e.1.reading]
  have := e.1.fast
  omega

theorem outcome (i : Nat) :
    (separation p w (row p w) c i<0 ↔ (line p w i).head?=some false) ∧
    (separation p w (row p w) c i=0 ↔ (line p w i).head?=some true) ∧
    (0<separation p w (row p w) c i ↔ line p w i=[]) := by
  have v := actual p w c i
  rw [stored] at v
  rw [relative]
  have general (a b : Nat) (u : Word) (f : classify a b=u.head?) :
      ((a:Int)-↑b<0 ↔ u.head?=some false) ∧
      ((a:Int)-↑b=0 ↔ u.head?=some true) ∧
      (0<(a:Int)-↑b ↔ u=[]) := by
    cases u with
    | nil => simp [classify] at f ⊢;omega
    | cons d v =>
      cases d <;> simp [classify] at f ⊢ <;> omega
  exact general _ _ _ v

theorem terminal (i : Nat) :
    0<separation p w (row p w) c i ↔ line p w i=[] := (outcome p w c i).2.2

theorem cofinal (service : Nat → Prop) (live : ∀n,∃i,n≤i ∧ service i) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ 0<separation p w (row p w) c i) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  apply Iff.trans _ (Penta.Observer.cofinal p p w service live (fun _ => 0) cut)
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
    (terminal p w c i).trans (Penta.Observer.actual ..).symm

theorem permanent :
    (∃i,∀j,i≤j → 0<separation p w (row p w) c j) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,d⟩
    exact ⟨i,(terminal p w c i).mp (d _ (Nat.le_refl i))⟩
  rintro ⟨i,a⟩
  refine ⟨i,fun j l => (terminal p w c j).mpr ?_⟩
  have v := Penta.Observer.stable p p w (n:=i) a l 0
  exact (Penta.Observer.actual ..).mp v

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def signal (i : Nat) := separation Penta.Fixed.source (Penta.Fixed.input q s) (row Penta.Fixed.source (Penta.Fixed.input q s)) c i

theorem universal :
    (∃i,0<signal c q s i) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun i => terminal Penta.Fixed.source (Penta.Fixed.input q s) c i

theorem forever :
    (∃i,∀j,i≤j → 0<signal c q s j) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (permanent Penta.Fixed.source (Penta.Fixed.input q s) c).trans (Penta.Fixed.correct q s)

theorem skipped (a b : Nat → Nat) (service : Nat → Prop)
    (live : ∀n,∃i,n≤i ∧ service i) (cut : Nat) :
    (∃i,cut≤i ∧ service i ∧ 0<signal (Short.trials a b) q s i) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (cofinal Penta.Fixed.source (Penta.Fixed.input q s) _ service live cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Cone
