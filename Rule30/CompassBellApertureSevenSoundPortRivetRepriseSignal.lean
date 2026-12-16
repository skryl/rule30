import Rule30.CompassBellApertureSevenSoundPortRivetReprisePanel
import Rule30.WatchHeadCanalForkHead

/-! At the selected launch the literal one reaches the open panel.
The lower-ranked companion has the same clock rate, launch count
offset, address and position. It enters the infinite negative lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Panel
open Compass.Pulse (Word)

variable (s : Panel)

theorem display (w : Word) :
    run (s.row w) s.time s.stop=
      s.top.phase (shift s.top s.j s.z+(Queue.launch 0 w+s.u)) (s.top.ray (s.j+1)) := by
  have a := s.high w s.u s.pin (Int.le_refl _)
  rwa [Ruler.frame,show s.top.period*s.u=s.time from rfl,
    show s.pin+↑s.time=s.stop by unfold pin;omega,
    show s.pin-s.root=s.top.ray (s.j+1) by unfold root;omega,age,Nat.add_assoc] at a

theorem pinValue (w : Word) :
    (s.clock w).row s.u ((s.clock w).tap (s.j+1))=run (s.row w) s.time s.stop := by
  rw [s.focus,Fast.Clock.row,Ruler.frame,show (s.clock w).P*s.u=s.time from rfl,
    show s.pin+↑s.time=s.stop by unfold pin;omega]
  rfl

theorem finite (w : Word) :
    Lower (s.row w) (533*↑(s.n+1:Nat)) 8 ∧
    ∀i>s.root+↑s.data.length+1,s.row w i=false := by
  refine ⟨(s.ready w).initial,?_⟩
  intro i h
  rw [s.start _ _ (by omega),Latch.translate,Latch.blank _ _ (by omega)]

variable {w v : Word} {b : Bool}

theorem head (h : s.z≤s.j) (e : Queue.launch 0 w+s.u=Queue.launch s.j (b::v)) :
    run (s.row w) s.time s.stop=b := by
  rw [s.display,e]
  exact literal _ _ _ h _ _

theorem early (h : s.z≤s.j) (e : Queue.launch 0 w+s.u+gap s.z=Queue.launch s.j (true::v)) :
    run (s.row w) s.time s.stop=false := by
  rw [s.display]
  exact previous _ _ _ h _ e

theorem decision (w : Word) (e : run (s.row w) s.time s.stop=b) :
    Pin.Verdict (run (s.row w)) s.time s.n b ∧
    Pin.Verdict (Pin.change (s.row w) s.stop s.time) s.time s.n (!b) := by
  subst b
  exact ⟨(s.ready w).result.1,(s.ready w).reverse⟩

def edited (w : Word) : Row :=
  fun i=>Pin.change (s.row w) s.stop s.time s.time (i+↑s.time)

theorem reject (e : Queue.launch 0 w+s.u=Queue.launch s.j (true::v)) (k : Nat) (r : Word) :
    ¬(s.clock w).parse (s.edited w) k (true::r)=true := by
  apply Fork.noOne (j:=s.j) (v:=v) (n:=s.u) e _ k r
  rw [s.focus]
  have sig (i : Int) :
      (s.clock w).row s.u i=run (s.row w) s.time (i+↑s.time) := rfl
  constructor
  · rw [sig,edited,Pin.change,if_neg (by omega),Nat.sub_self,run,Sentry.flip,Tower.trial,
      if_pos (show s.pin+↑s.time=s.stop by unfold pin;omega)]
    simp [pin]
  intro i hi
  rw [sig,edited,Pin.change,if_neg (by omega),Nat.sub_self,run,Sentry.flip,Tower.trial,if_neg (by unfold pin at hi;omega)]

end Reprise.Panel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
