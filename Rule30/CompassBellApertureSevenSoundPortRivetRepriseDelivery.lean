import Rule30.CompassBellApertureSevenSoundPortRivetRepriseArm

/-! The accepted copy and the ensuing packet share the unedited
Rule 30 history. One intervention on that very launch suppresses
all future reports and precludes every occupied Queue parse there. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)

variable (w : Word) (k n : Nat)

theorem earlierParent : tick w k n true (delay w+13)<date w k n := by
  rw [←contact]
  exact earlier w k n true (by unfold copyAt stage;omega)

theorem missed (m : Nat) (h : m<k) :
    parses w k n true (copyAt w m) (true::rest m) ∧
    tick w k n true (copyAt w m)<date w k n ∧
    ¬Sound.alarmBit.fires (run (board w k n true) (tick w k n true (copyAt w m))) := by
  have a : tick w k n true (copyAt w m)<date w k n := by
    rw [←contact]
    exact earlier w k n true (by unfold copyAt stage;omega)
  exact ⟨repeated w k n m,a,((active w k n).1.before _ (by unfold Pin.first Pin.laps Pin.epoch;omega)).silent⟩

theorem sender :
    let c := clock w k n true
    let i := copyAt w k
    let q := c.tap (3*i+1)
    let d := date w k n
    let a := visit w k n true i
    tick w k n true i=d ∧ c.parse a (3*i) (true::rest k)=true ∧
      a q=true ∧ q+↑d=site w k n ∧ run (board w k n true) d (site w k n)=true := by
  have q : (clock w k n true).tap (3*copyAt w k+1)+↑(date w k n)=site w k n := by
    change ((slot w k n).clock _).tap ((slot w k n).j+1)+↑(slot w k n).time=(slot w k n).stop
    rw [Panel.focus,Panel.pin,Int.sub_add_cancel]
  dsimp only
  refine ⟨contact w k n,repeated w k n k,?_,q,signal w k n true⟩
  rw [actual,contact,Ruler.frame,q,signal]

theorem veto :
    let x := edited w k n true
    let d := date w k n
    Pin.Rest x ∧ (∀i<d,x i=run (board w k n true) i) ∧
      x d=Sentry.flip (run (board w k n true) d) (site w k n) ∧
      ∀j v,¬(clock w k n true).parse (fun i=>x d (i+↑d)) j (true::v)=true := by
  refine ⟨(active w k n).2,fun i l=>if_pos l,?_,?_⟩
  · simp [edited,Pin.change,run]
  exact (slot w k n).reject (onTime w k n)

theorem packet (r : Nat) :
    let t := date w k n
    let p := Pin.base t n-41*↑r
    Pulse (run (board w k n true) (t+(37+129*r))) p ∧
      ∀u,t+32≤u → u<t+(37+129*r) → ¬hit (run (board w k n true) u) p := by
  let t := date w k n
  have f := Pin.Ready.signal (setup w k n true) (signal w k n true) r
  refine ⟨by rw [run_add];exact f.1,?_⟩
  intro u l h
  rw [show u=t+(u-t) by omega,run_add]
  exact f.2 _ (by omega) (by omega)

theorem lock (r u : Nat) (l : date w k n+32≤u) :
    ¬hit (run (board w k n false) u) (Pin.base (date w k n) n-41*↑r) := by
  rw [show u=date w k n+(u-date w k n) by omega,run_add]
  exact Pin.Ready.silent (setup w k n false) (signal w k n false) r _ (by omega)

theorem arrival : Canal.First (board w k n true) 0 (13*lap w k n+3) ∧
    Pulse (run (board w k n true) (13*lap w k n+3)) 0 :=
  (setup w k n true).arrival (signal w k n true)

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
