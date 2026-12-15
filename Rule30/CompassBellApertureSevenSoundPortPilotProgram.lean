import Rule30.CompassBellApertureSevenSoundPortPilotContact
import Rule30.CompassBellApertureSevenSoundPortPilotPlan

/-! An ordinary Fast.Queue with a raw cyclic table. The selected
boundary can be an arbitrarily deep generation, including the
first genuine empty tape. Every previous command is on this orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open CTS (Program halted)
open Flare.Focus
open Watched.Control.Seven.Edge

variable (p : Program) (d n : Nat) (w : Word)

def index := (plan p w d).index
def age := (plan p w d).age
def endAt := Path.state p w (index p d w)
def slot : Slot := ⟨Fast.raw p,3*index p d w,age p d w,n⟩
def code := encode (slot p d n)
def board := (code p d n).row w
def reader := (slot p d n w).clock w
def date := (slot p d n w).time
def position := (slot p d n w).base+31
def loss := arrival (date p d n w) n+1

theorem installed : board p d n w=(slot p d n w).row w := placed _ _

theorem raw : (reader p d n w).Loaded p :=
  (slot p d n w).loaded p rfl w

theorem header (i : Nat) :
    let c := reader p d n w
    c.table (Fast.shape p).sum (c.row i)=Fast.raw p :=
  (reader p d n w).rawRead (raw p d n w) i

theorem origin : (reader p d n w).E=Queue.launch 0 w := rfl

theorem live : Path.live p w (index p d w) := (accurate p w d).real

theorem ageEq : age p d w=Path.elapsed p w (index p d w) :=
  (accurate p w d).elapsed

theorem boundary :
    Queue.launch 0 w+age p d w=Queue.launch (3*index p d w) (endAt p d w).tape :=
  (accurate p w d).equation

theorem visit {i : Nat} (l : i<index p d w) :
    let c := reader p d n w
    let r := Path.elapsed p w i
    let s := Path.state p w i
    c.P*r<date p d n w ∧ c.State s r ∧ c.parse (c.row r) (3*i) s.tape=true ∧
    ∃t,0<t ∧ (∀a,c.RawMove (Fast.shape p) (c.row r) a ↔ a=t) ∧
      r+t=Path.elapsed p w (i+1) ∧ c.State (CTS.next s) (r+t) := by
  have b := Path.earlier (raw p d n w) (origin p d n w) (live p d w) l
  rw [←ageEq] at b
  exact ⟨Nat.mul_lt_mul_of_pos_left b (reader p d n w).positive,
    Path.move (raw p d n w) (origin p d n w) (fun j h => live p d w j (by omega))⟩

theorem finalState :
    let c := reader p d n w
    let a := age p d w
    c.State (endAt p d w) a ∧
    ∀j v,c.parse (c.row a) j v=true ↔ (j=3*index p d w ∧ v=(endAt p d w).tape) :=
  ⟨⟨_,(Path.reaches (live p d w)).1,boundary p d w⟩,
    (reader p d n w).parsed (n:=age p d w) (boundary p d w)⟩

theorem tap :
    let c := reader p d n w
    let q := c.tap (3*index p d w+2)
    q+↑(date p d n w)=position p d n w ∧
    c.row (age p d w) q=(endAt p d w).tape.isEmpty ∧
    run (board p d n w) (date p d n w) (position p d n w)=(endAt p d w).tape.isEmpty := by
  let s := slot p d n w
  have a : Queue.launch 0 w+s.u=Queue.launch s.j (endAt p d w).tape := boundary p d w
  rw [installed]
  refine ⟨?_,s.literal a,s.tip a⟩
  change (s.clock w).tap (s.j+2)+↑s.time=s.base+31
  rw [s.focus,Slot.pin,Int.sub_add_cancel]

theorem empty :
    Sound.Failed (board p d n w) ↔ halted (endAt p d w) := by
  rw [installed]
  exact (slot p d n w).exact (w:=w) (v:=(endAt p d w).tape) (boundary p d w)

theorem transport :
    PacketSeen (board p d n w) ↔ halted (endAt p d w) := by
  rw [installed]
  exact (slot p d n w).detected (w:=w) (v:=(endAt p d w).tape) (boundary p d w)

theorem rawDecision :
    let c := reader p d n w
    Sound.Failed (board p d n w) ↔
      ¬∃t,c.RawMove (Fast.shape p) (c.row (age p d w)) t := by
  dsimp only
  rw [empty,((reader p d n w).rawTransition (raw p d n w) (finalState p d n w).1).1]
  simp

theorem yes (h : halted (endAt p d w)) :
    Return.Ready (run (board p d n w) (date p d n w+55)) (Latch.distance (date p d n w) (13*n)) ∧
    Sound.Break (board p d n w) (loss p d n w) ∧
    ∀k,Sound.face (run (trial (run (board p d n w) (date p d n w)) (position p d n w) false) k)=
      Sound.beat (date p d n w+k) := by
  have a := boundary p d w
  rw [show (endAt p d w).tape=[] from h] at a
  rw [installed]
  exact (slot p d n w).notice (w:=w) a

theorem no (h : ¬halted (endAt p d w)) :
    Sound.Rings (board p d n w) ∧ ¬PacketSeen (board p d n w) := by
  refine ⟨?_,mt (transport p d n w).mp h⟩
  have a := boundary p d w
  cases g : (endAt p d w).tape with
  | nil => exact False.elim (h g)
  | cons b v =>
    rw [g] at a
    rw [installed]
    exact (slot p d n w).hush (w:=w) (b:=b) (v:=v) a

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
