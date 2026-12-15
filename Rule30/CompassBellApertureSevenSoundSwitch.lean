import Rule30.CompassBellApertureSevenSoundDuring

/-! A single edit at the start of the actual marked command
invalidates every marked parse and prevents all phase errors. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Tower.Sentry
open Tower.Sentry renaming flip → flipCell
open Flare
open Focus.Path (elapsed seed)

variable (q : Pair) (b : Bool)

theorem first :
    let c := q.clock true
    c.RawReport (Fast.shape q.prog) q.plan.mark.val q.index 0 ∧
    (∀j<q.index,¬c.RawReport (Fast.shape q.prog) q.plan.mark.val j 0) ∧
    Canal.Age.Run q.prog c 0 q.index q.age ∧
    c.Mark q.prog.size q.plan.mark.val (c.row q.age) := by
  have r := (q.reports true (i:=q.index) (fun _ => Nat.le_refl _)).mpr q.marked
  refine ⟨r,fun j h e => (q.before j h).2 ((q.reports true (i:=j)
    (fun _ => Nat.le_of_lt h)).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Canal.Age.raw (q.loaded true) r
  have a := g.edge (w:=q.raw true) rfl
  change ignite 0 (q.raw true)+u=ignite (3*q.index) (q.stateAt true q.index).tape at a
  rw [q.copyAt true (fun _ => Nat.le_refl _)] at a
  have h : u=q.age := Nat.add_left_cancel (a.trans q.arrival.symm)
  rw [←h];exact ⟨g,z⟩

theorem occupied :
    let c := q.clock true
    ∃ w,c.E+q.age=ignite (3*q.index) (true::w) := by
  have a := q.marked.2
  have e := q.arrival
  rw [rank] at e
  cases z : (Focus.Path.state q.plan.prog (q.raw true) q.index).tape with
  | nil => rw [z] at a;contradiction
  | cons b w =>
    rw [z] at a e
    have h : b=true := Option.some.inj a
    rw [h] at e
    exact ⟨w,e⟩

def edit := Canal.Fork.cut (q.clock b) (3*q.index+1) q.time

theorem erased :
    let c := q.clock true
    ¬c.Mark q.prog.size q.plan.mark.val (Canal.Fork.viewed c (3*q.index+1) q.time 0) := by
  obtain ⟨_,e⟩ := q.occupied
  exact Canal.Fork.noMark e
    (Canal.Fork.contrast (t:=q.time) (d:=0) (m:=q.age) rfl) _ _

theorem flip :
    q.edit b=flipCell (run (q.physical b) q.time) q.port := by
  rw [edit,Canal.Fork.cut,(q.signal b).1];rfl

theorem switched (j : Nat) : Shell.Input (view (q.edit b) j) (Shell.base q.time j) (!b) := by
  have g := (Shell.across (q.entered b) j).1
  rw [Sound.live,Nat.zero_add] at g
  have e : Shell.base q.time j+33-533*↑j=q.port := by
    unfold port Shell.base Shell.distance Canal.site;omega
  rw [q.flip b,flipCell,(q.signal b).2]
  have z : ∀i<Shell.base q.time j+33,
      view (Tower.trial (run (q.physical b) q.time) q.port (!b)) j i=
        view (run (q.physical b) q.time) j i := by
    intro i l
    rw [view,Tower.trial,if_neg (by omega)];rfl
  exact ⟨(Shell.same g z).1,by rw [view,Tower.trial,if_pos e]⟩

theorem reversal (j : Nat) :
    alarmBit.eventually (view (q.edit b) j) ↔ b=false :=
  (Shell.control (q.switched b j)).1.trans (iff_of_eq (Bool.not_eq_true' b))

theorem protectedAll (j : Nat) :
    Landing.InPhase (view (q.edit true) j) q.time := Shell.kept (q.switched true j)

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope.Pair
