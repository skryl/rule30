import Rule30.CompassBellCrestGlimpseRibbon
import Rule30.CompassBellCrestRibbonWire

/-!
At every monitored source phase the detector sees exactly 0
followed by the head symbol. The same bit travels through two
intermediate physical rows, and a change at one earlier site
suffices to reverse the two-cell reading.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Pulse (Word)
open Queue.Flare (Armed)
open Queue.Flare.Relay (atStep)
open Ribbon (code setHead)
open Relay (Before listen Contact force)

variable {x : Row} {q : Bool} {w : Word} {k : Nat}

theorem carries (h : Contact x q) :
    run x 4 7=false ∧ run x 4 8=(!q) := by
  cases q
  · exact (edgeFires _ _).mp ((firstFour h.1 h.2 4 (by decide)).mpr rfl)
  have g : Armed x 9 := h
  have e := (g.prefix 4 (by decide)).1
  rw [e _ (by decide),e _ (by decide)]
  decide

theorem raw (e : Before w (3*k+1)) :
    let x := snapshot w (3*k+1)
    x 7=false ∧ x 8=(atStep w (3*k+1)).tape.head?.getD false := by
  dsimp only [snapshot]
  rw [show clock (3*k+1)=listen k+4 by unfold clock listen;omega,run_add,Ribbon.head e]
  exact carries (Ribbon.checked e).2.1

theorem line (e : Before w (3*k+1)) :
    let x := Ribbon.snapshot w (3*k+1)
    let y := run x 11
    let z := run y 4
    x 17=(atStep w (3*k+1)).tape.head?.getD false ∧
    y 12=(!x 17) ∧ z 7=false ∧ z 8=x 17 ∧
    (∀ b,run (force y b) 4 7=false ∧ run (force y b) 4 8=(!b)) ∧
    Arrived (setHead x true) 9 15 ∧
    ∀ t<26,¬trigger.fires (run (setHead x false) t) := by
  let u := Ribbon.snapshot w (3*k+1)
  have given : u 17=(atStep w (3*k+1)).tape.head?.getD false := (Ribbon.literalHead e).2
  have ready := Ribbon.valid e
  have y : run u 11=run (code.row w) (listen k) := by
    rw [show u=run (code.row w) (Ribbon.clock (3*k+1)) from rfl,←run_add,
      show Ribbon.clock (3*k+1)+11=listen k by unfold Ribbon.clock listen;omega]
  have z : run (run u 11) 4=snapshot w (3*k+1) := by
    rw [y,←run_add,snapshot,show listen k+4=clock (3*k+1) by unfold clock listen;omega]
  refine ⟨given,?_,?_,?_,?_,?_,?_⟩
  · change run u 11 12=(!u 17)
    rw [given,y,Ribbon.head e,Bool.not_not]
  · exact z.symm ▸ (raw e).1
  · change run (run u 11) 4 8=u 17
    rw [z,given];exact (raw e).2
  · intro b
    have c : Contact (run u 11) (run u 11 12) := by rw [y];exact (Ribbon.checked e).2.1
    exact carries (c.replace b)
  · exact (transport (n:=0) (Ribbon.changed ready true) _).mpr (Ribbon.high ready).2
  intro t l v
  have h := Ribbon.changed ready false
  have g : ∃ j,Queue.Flare.Port.request (setHead u false) 9 j :=
    (Queue.Flare.Port.exact (n:=0) h).mp ((alarm (n:=0) h).mp ⟨_,v⟩)
  obtain ⟨j,b⟩ := g
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases f : ∃ i<j,Queue.Flare.Port.request (setHead u false) 9 i
    · obtain ⟨i,r,c⟩ := f
      exact ih i r c
    have p : j≠0 := by rintro rfl;exact Bool.false_ne_true b.2
    exact (send h ⟨b,fun i r c => f ⟨i,r,c⟩⟩).2 _ (by omega) v

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
