import Rule30.CopperOctaveBranch

/-! Two independent Rule 30 diagnostics. A launch flip reverses the later sample and excludes all old-head parses. A later contact flip reverses reception including permanent silence. -/
namespace Rule30.Copper.Octave
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (q : Socket) (v : Word)
def real := q.time v q.command
def raw := (q.sender v).tap (q.command+1)-q.station+↑(real q v)
def disturb := Copper.flip (run (q.encoding.row v) (real q v)) (raw q v)
def toggle := Copper.flip (run (q.encoding.row v) q.tick) q.origin

theorem late :
    (q.sender v).tap (q.command+1)-q.station+↑q.tick=q.origin := by
  rw [q.tap]
  have h := q.place
  have g := q.position
  omega

theorem critical (h : real q v≤q.tick) :
    run (disturb q v) (q.tick-real q v) q.origin=
      (!run (q.encoding.row v) q.tick q.origin) := by
  unfold disturb
  apply Unison.transport _ _ _ _ _ h
  have l := late q v
  unfold raw
  omega

theorem reject (b : Bool) (u : Word)
    (h : age 0 v+q.strobe v q.command=age q.command (b::u)) (i : Nat) (w : Word) :
    let x : Row := fun j => disturb q v (j-q.station+↑(real q v))
    ¬parse (q.sender v) q.width x i (b::w)=true := by
  have d : (q.sender v).E+q.strobe v q.command=age q.command (b::u) := h
  refine Queue.Binary.noHead d ?_ i w
  have e (j : Int) :
      (q.sender v).row (q.strobe v q.command) j=
        run (q.encoding.row v) (real q v) (j-q.station+↑(real q v)) :=
    (q.physical v _ j).symm
  constructor
  · dsimp only
    rw [disturb,e,Copper.flip,raw,if_pos rfl]
    exact fun a => (Bool.not_eq_self _).mp a
  intro j l
  dsimp only
  rw [disturb,e,Copper.flip,if_neg (by unfold raw;omega)]

theorem plate : Coupler.Panel (toggle q v) (41*↑q.links) := by
  have a := q.panel v
  have r : q.station+41*↑q.links=q.port := by unfold Socket.station;omega
  constructor
  · intro i
    rw [toggle,Copper.flip,if_neg (by unfold Socket.origin;omega),q.installed,Socket.start,
      Copper.translate,show q.station+(41*↑q.links-↑i)=q.port-↑i by omega]
    exact a.1 i
  intro i h
  rw [toggle,Copper.flip,if_neg (by unfold Socket.origin;omega),q.installed,
    Socket.start,Copper.translate,show q.station+(41*↑q.links+1+↑i)=q.port+1+↑i by omega]
  exact a.2 i h

theorem effect :
    Watched.alarm.eventually (toggle q v) ↔ run (q.encoding.row v) q.tick q.origin=true := by
  have p := plate q v
  have r : toggle q v (41*↑q.links+31)=(!run (q.encoding.row v) q.tick q.origin) := by
    rw [show 41*↑q.links+31=q.origin by unfold Socket.origin;omega,toggle,Copper.flip,if_pos rfl]
  have a : 41*(q.links:Int)-41*↑q.links=0 := by omega
  constructor
  · rintro ⟨t,h⟩
    rw [atZero,←a] at h
    by_cases g : run (q.encoding.row v) q.tick q.origin=true
    · exact g
    exact False.elim ((p.block (by rw [r,Bool.eq_false_iff.mpr g];rfl)).1 _ _ h)
  intro g
  have x := (p.send (by rw [r,g];rfl) q.links).1.1
  exact ⟨_,(atZero _).mpr (by rw [a] at x;exact x)⟩

end Rule30.Copper.Octave
