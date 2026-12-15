import Rule30.CompassBellApertureSevenSoundQuorum
import Rule30.CompassBellApertureSevenSoundLatePair

/-! Two temporal double zeros and the first spatial 00 occur inside
the actual command interval that reads the marked symbol. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Two
open Rotor.Front.Pair.Compass.Queue
open Flare

variable (q : Envelope.Pair) {b : Bool} {i : Nat}

theorem inside (j : Nat) (l : j<q.time) :
    let x := view (q.physical true) j
    let t := Shell.date q.time j
    q.start true q.index<t ∧ t+98<q.start true (q.index+1) ∧
      Break x t ∧ Echo.Error x (t+13) ∧ Both x (t+98) := by
  have g := q.timer j (by omega)
  have a := (q.timer (j+1) l).2.1
  rw [q.encoded] at g
  have e := Shell.across (q.entered true) j
  rw [Nat.zero_add] at e
  refine ⟨g.1,?_,g.2.2,multiple e⟩
  unfold Shell.date at a ⊢
  omega

private theorem original (x : Row) : view x 0=x := by
  funext i
  simp [view]

theorem during (pos : 0<q.time) (h : q.Live b i) :
    q.plan.marked (q.tape b i) ↔
    ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ Two.alarm.fires (run (q.physical b) t) := by
  constructor
  · intro g
    obtain ⟨rfl,rfl⟩ := q.last h g
    obtain ⟨l,m,_,_,u⟩ := inside q 0 pos
    rw [original] at u
    exact ⟨_,by omega,m,u.now⟩
  rintro ⟨t,_,l,g⟩
  cases b
  · exact False.elim (Bool.false_ne_true ((output (q.entered false)).1.mp ⟨t,g⟩))
  apply Classical.byContradiction
  intro e
  have a := q.bound (q.nextLive h e)
  exact (direct (q.entered true)).earlier t (by unfold Shell.date;omega) g

theorem command (pos : 0<q.time) (h : q.Live b i) :
    let c := q.clock b
    c.RawReport (Fast.shape q.prog) q.plan.mark.val i 0 ↔
      ∃t,q.start b i≤t ∧ t<q.start b (i+1) ∧ Two.alarm.fires (run c.x t) :=
  (q.reports b h).trans (during q pos h)

def sim (pos : 0<q.time) : Simulation (@CTS.next q.plan.prog) q.plan.marked Two.alarm where
  Rel := q.Rel
  finish := by
    intro s x r g
    cases r with
    | read b i h =>
      obtain ⟨t,l,_,a⟩ := (during q pos h).mp g
      refine ⟨t-q.start b i,?_⟩
      rw [Envelope.Pair.scene,←run_add,Nat.add_sub_of_le l]
      exact a
  advance := by
    intro s x r g
    cases r with
    | read b i h =>
      have p := q.rises h
      have z := q.nextLive h g
      refine ⟨q.start b (i+1)-q.start b i,by omega,?_,?_⟩
      · have e : CTS.next (q.tape b i)=q.tape b (i+1) := (Focus.Path.successor ..).symm
        rw [e,Envelope.Pair.scene,←run_add,Nat.add_sub_of_le (by omega)]
        exact .read _ _ z
      intro j l f
      rw [Envelope.Pair.scene,←run_add] at f
      exact g ((during q pos h).mpr ⟨_,by omega,by omega,f⟩)

theorem init (pos : 0<q.time) (b : Bool) :
    (sim q pos).Rel (CTS.initial q.plan.prog (q.raw b)) (q.code.row (q.raw b)) := by
  rw [q.encoded]
  exact q.init b

theorem after (v : Envelope.Late) : 0<v.compile.time := by
  let p := v.compile
  have l : 0<p.index := Nat.lt_of_le_of_lt (Nat.zero_le _) v.late
  have s := p.rises (b:=true) (i:=0) (fun _ => Nat.zero_le _)
  have f : p.start true 1≤p.time := p.bound (fun _ => l)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le s f)

end Rule30.Watched.Control.Seven.Edge.Sound.Two
