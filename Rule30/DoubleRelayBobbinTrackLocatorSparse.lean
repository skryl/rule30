import Rule30.DoubleRelayBobbinTrackLocatorDeadline

/-! On the original compiled latch input, literally the command reader's complete set of positive ticks can be reproduced by one anchored stationary column with external computation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

namespace Probe
open Queue.Diagonal (column Column)

def guess (p : CTS.Program) (t : Nat) := Origin.prior (t/(Queue.panel p).P)

/-- Any candidate tick names a unique prospective initial word.
Consult only its sparse certificate, requiring every query to be
available strictly before this tick. -/
def ring (p : CTS.Program) (g : Nat) (C : Column) (t : Nat) : Bool :=
  let u := guess p t
  decide (1000000*due p g u 2<t) && passes p g C u && verify p u t

variable {p : CTS.Program} {g t : Nat} {u w : Word} {C D : Column}

theorem past (h : ∀j<t,C j=D j) : ring p g C t=ring p g D t := by
  unfold ring
  dsimp only
  by_cases l : 1000000*due p g (guess p t) 2<t
  · rw [window (p:=p) (g:=g) (u:=guess p t) (C:=C) (D:=D)
       (fun i e => h i (by omega))]
  simp [l]

theorem law (q : p.size=8) :
    ring p g (column (field p g w)) t=true ↔
    1000000*due p g w 2<t ∧ guess p t=w ∧ present p w t := by
  unfold ring
  simp only [Bool.and_eq_true,decide_eq_true_eq,authenticated,checked q]
  constructor
  · rintro ⟨⟨l,e⟩,h⟩
    rw [e] at l h
    exact ⟨l,e,h⟩
  rintro ⟨l,e,h⟩
  rw [e]
  exact ⟨⟨l,rfl⟩,h⟩

theorem precise {P v : Word} (l : 1<v.length)
    (h : g≤(Queue.panel (Latch.table P)).P) :
    ring (Latch.table P) g (column (field (Latch.table P) g (Weave.input v))) t=true ↔
    ∃n,Latch.Sensor.event P v n t := by
  rw [law (by rfl)]
  constructor
  · exact fun z => z.2.2
  rintro ⟨n,e⟩
  have u := consumed l e
  have a := (Origin.current (p:=Latch.table P) (w:=Weave.input v) e rfl).1
  exact ⟨early a u h,(a.strobes.full u).2,n,e⟩

theorem unique (q : p.size=8) (a : present p w t) (b : present p u t) : w=u := by
  obtain ⟨n,e⟩ := a
  obtain ⟨m,d⟩ := b
  have eq : n=m := (at_rank q e).symm.trans (at_rank q d)
  subst m
  apply Origin.injective (p:=p)
  exact Nat.add_right_cancel ((Origin.date_iff.mp (Origin.current e q).1).trans
    (Origin.date_iff.mp (Origin.current d q).1).symm)

/-- Against all raw Queue inputs on this program, the exact positive
decision has no earlier possible last sample. -/
theorem tight (q : p.size=8) (h : present p w t) (g : Nat) :
    let v := w++[false]
    let x := column (field p g w)
    let y := column (field p g v)
    let r := due p g w 2
    (∀s<r,x s=y s) ∧ x r≠y r ∧ ¬present p v t := by
  refine ⟨(sharp p g w).1,(sharp p g w).2,fun f => ?_⟩
  have z := congrArg List.length (unique q h f)
  simp at z

end Probe

end Rule30.DoubleRelay.Bobbin.Track.Locator
