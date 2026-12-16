import Rule30.QueueVetoChorusAct

/-! A common adapter for every installation with the same deadline.
Only the public Flare background enters the western data. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

def background (t : Nat) (j : Int) := bit (38+39*↑t+j)
def drive (t : Nat) (i : Fin t) :=
  let j : Int := 2-↑t+↑i.val
  (background i.val j,background i.val (j+1))

def west (t : Nat) := DoubleRelay.Bobbin.Track.Quiet.Dock.west t (drive t) 280 template

def install (t : Nat) (x : Row) : Row := fun i =>
  if i<281-↑t then west t i else x (i-279)

structure ReadyAt (x : Row) (t : Nat) : Prop where
  start : ∀ j≤2,x j=background 0 j
  before : ∀ u<t,run x u 2=Penta.Chorus.high u

variable {x : Row} {t u : Nat} {i : Int}

theorem westRun (h : ReadyAt x t) (l : u<t) (p : i≤2) :
    run x u i=background u i := by
  induction u generalizing i with
  | zero => exact h.start i p
  | succ u ih =>
    by_cases q : i=2
    · rw [q,h.before _ l]
      unfold Penta.Chorus.high Column.Heartbeat.high Column.idle Column.offset background
      exact same (by unfold site;omega)
    rw [run,step,ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]
    unfold background
    rw [←Int.add_sub_assoc,←Int.add_assoc,Rotor.Front.Pair.Compass.Queue.Flare.tick]
    exact same (by omega)

def desired (x : Row) (t : Nat) : Row := fun i =>
  if i<281 then template i else run (Beam.east x 279) t i

def fitted (t : Nat) (x : Row) := repair (Beam.east x 279) t 280 (desired x t)

theorem restoreAt (x : Row) (t : Nat) :
    run (fitted t x) t=desired x t ∧
    ∀s≤t,∀i>(280:Int)-↑t+↑s,run (fitted t x) s i=run (Beam.east x 279) s i := by
  apply restore
  intro j l
  rw [desired,if_neg (by omega)]

theorem upper (x : Row) (t u : Nat) (i : Int) (l : 281-↑t+↑u≤i) :
    run (fitted t x) u i=run x u (i-279) := by
  induction u generalizing i with
  | zero =>
    rw [(restoreAt ..).2 _ (by omega) _ (by omega),Beam.translate]
  | succ u ih =>
    rw [run,step,run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show i-1-279=i-279-1 by omega,show i+1-279=i-279+1 by omega]

theorem reconstructed (h : ReadyAt x t) : install t x=fitted t x := by
  funext j
  rw [install]
  split
  next l =>
    apply DoubleRelay.Bobbin.Track.Quiet.Dock.solve
    · intro i p
      rw [(restoreAt ..).1,desired,if_pos (by omega)]
    · intro s
      dsimp only [drive]
      rw [upper _ _ _ _ (by omega),upper _ _ _ _ (by omega),
        westRun h s.isLt (by omega),westRun h s.isLt (by omega)]
      congr 2 <;> omega
    omega
  next l => exact (upper x t 0 _ (by omega)).symm

theorem covered (h : ReadyAt x t) : Fits (run (install t x) t) := by
  intro j l
  rw [reconstructed h,(restoreAt ..).1,desired,if_pos l]

theorem rays (h : ReadyAt x t) (u : Nat) (i : Int) (l : 2-↑t+↑u≤i) :
    run (install t x) u (i+279)=run x u i := by
  rw [reconstructed h,upper _ _ _ _ (by omega),Int.add_sub_cancel]

theorem read (h : ReadyAt x t) (l : u≤t) : run (install t x) u 281=run x u 2 :=
  rays h _ 2 (by omega)

theorem common (t : Nat) (x y : Row) (i : Int) (l : i<281-↑t) :
    install t x i=install t y i := by rw [install,install,if_pos l,if_pos l]

end Rule30.QueueVeto.Chorus
