import Rule30.WatchHeadCanalChime

/-! Occurrence of the bare four ray values does not by itself
determine the output. Two different initial alterations retain a
literal 0110 observation on the same rays and lock the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Watched.Control.Motion.Vault (Ray.walk)
open Watched.Control.Seven.Edge.Sound (Rings)

def rays (n : Nat) (x : Row) (t : Nat) : Input :=
  (run x t (site n+31+↑t),run x t (site n+30+↑t),
    run x t (site n+28+↑t),run x t (site n+25+↑t))

def sample (z t : Nat) : Input :=
  let y := Ray.walk z t
  (y.testBit 30,y.testBit 29,y.testBit 27,y.testBit 24)

theorem read (n z t : Nat) : rays n (lay (site n) 0 z) t=sample z t := by
  have h : Fast.Top (lay (site n) 0 z) (site n+1) z := upper _ _ _
  rw [sample,rays,←h.run t 30,←h.run t 29,←h.run t 27,←h.run t 24]
  unfold Ruler.frame
  simp only [show site n+1+↑(30:Nat)=site n+31 by omega,
    show site n+1+↑(29:Nat)=site n+30 by omega,
    show site n+1+↑(27:Nat)=site n+28 by omega,
    show site n+1+↑(24:Nat)=site n+25 by omega]

def damage (n : Nat) := flip (board n true) (site n+40)
def alterTop (n : Nat) := flip (board n true) (site n+41)

variable (n : Nat)

theorem early :
    rays n (board n true) 9=key ∧ rays n (board n true) 11=key ∧
    rays n (board n true) 112=key ∧ rays n (board n false) 112=key := by
  simp only [board,read]
  decide +kernel

theorem damaged : damage n=lay (site n) 0 (seed true ^^^ 2^39) := by
  rw [damage,board,show site n+40=site n+1+↑(39:Nat) by omega,complement]

theorem topEdit : alterTop n=lay (site n) 0 (seed true ^^^ 2^40) := by
  rw [alterTop,board,show site n+41=site n+1+↑(40:Nat) by omega,complement]

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem context :
    pins n (run (damage n) 170)=key ∧ Off (damage n) (site n) := by
  rw [damaged]
  change rays n _ 170=key ∧ _
  rw [read]
  exact ⟨by decide +kernel,silent (k:=221) (by decide +kernel) _⟩

theorem stillSends :
    Watched.Control.First (alterTop n) (stamp n) := by
  rw [topEdit]
  have p : inspect sends 1168 0 (seed true ^^^ 2^40)=true := by decide +kernel
  obtain ⟨h,g⟩ := signal p (site n)
  exact fires (deliver h g n).1

theorem controls :
    (rays 0 (board 0 true) 112=key ∧ rays 0 (board 0 false) 112=key ∧
      Rings (board 0 false)) ∧
    (pins 0 (run (board 0 true) 170)=key ∧ pins 0 (run (damage 0) 170)=key ∧
      Rings (damage 0)) :=
  ⟨⟨(early 0).2.2.1,(early 0).2.2.2,
    Watched.Control.Seven.Edge.Sound.quiet (lower _ _ _) (absent (negative 0))⟩,
    ⟨written 0,(context 0).1,Watched.Control.Seven.Edge.Sound.quiet
      (by rw [damaged];exact lower _ _ _) (absent (context 0).2)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
