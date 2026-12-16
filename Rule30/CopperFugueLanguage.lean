import Rule30.CopperFugueCycle

/-! The entire accepted language of a halting input is one shortest transcript followed by any number of copies of the same five-tile loop. No finite search bound is inferred. -/
namespace Rule30.Copper.Fugue
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding clock base
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Dial
open Queue.Flare
open Mill (base trace double)
open Mill.Socket (Hit Quiet deadline)
open Queue.Flare.Drift.Meet (station)
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Loom (address fires)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {x y : Ticket} {H : Prop}

private theorem least {r : Ticket → Prop} (a : ∃x,r x) :
    ∃x,r x ∧ ∀y,r y → rank x≤rank y := by
  obtain ⟨b,h⟩ := a
  suffices ∀k,∀z,rank z=k → r z → ∃x,r x ∧ ∀y,r y → rank x≤rank y from
    this _ _ rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z l g
    by_cases u : ∃y,r y ∧ rank y<k
    · obtain ⟨y,t,d⟩ := u
      exact ih _ d y rfl t
    exact ⟨z,g,fun y w => l.symm ▸ Nat.le_of_not_gt (fun p => u ⟨y,w,p⟩)⟩

variable (e : Emitter P v H)
include e

theorem single (a : fires (board P (Weave.input v) x))
    (b : fires (board P (Weave.input v) y)) (h : rank x=rank y) : x=y := by
  have g := ((exactAlarm e x).mp a).1
  rw [h] at g
  exact onlyOne _ _ (g.trans ((exactAlarm e y).mp b).1.symm)

theorem related (a : fires (board P (Weave.input v) x))
    (b : fires (board P (Weave.input v) y)) (h : rank x≤rank y) :
    ∃i,y=extend x i := by
  have g := ((exactAlarm e x).mp a).2
  have f := ((exactAlarm e y).mp b).2
  have d : iterateSource CTS.next (seed P) (rank y-rank x)=seed P := by
    rw [←g,←Code.plus,Nat.add_sub_of_le h,f,g]
  have u := (Track.Latch.triple_iff P _).mp (Track.Latch.sample P d)
  let i := (rank y-rank x)/40
  refine ⟨i,single e b ((recurring _ _ _ _).mpr a) ?_⟩
  rw [advance]
  unfold i
  omega

theorem complete (h : H) : ∃x,fires (board P (Weave.input v) x) := by
  obtain ⟨j,b⟩ := e.stable h
  have a : iterateSource CTS.next (initial P v) j=seed P := (b 0).1
  have t : j%8=0 := by rw [←Track.Latch.Clock.phase e,a];rfl
  obtain ⟨x,y,r⟩ := blocks (history (initial P v) j) (n:=j/8) (by rw [count];omega)
  refine ⟨x,(exactAlarm e x).mpr ?_⟩
  rw [show rank x=j by unfold rank;omega]
  exact ⟨y,a⟩

theorem language (h : H) :
    ∃x,∀y,fires (board P (Weave.input v) y) ↔ ∃i,y=extend x i := by
  obtain ⟨x,a,b⟩ := least (r:=fun z => fires (board P (Weave.input v) z)) (complete e h)
  refine ⟨x,fun y => ⟨fun g => related e a g (b y g),?_⟩⟩
  rintro ⟨i,rfl⟩
  exact (recurring _ _ _ i).mpr a

end Rule30.Copper.Fugue
