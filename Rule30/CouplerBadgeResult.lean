import Rule30.CouplerBadgeCode

/-! On one ordinary physical row, all eastern listeners read
the true input after waking. Meanwhile the original raw
instruction table continues to implement the live queue. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)

open Queue.Flare.Focus.Path (elapsed state)

variable (p : CTS.Program) (u : Word)

def tip := endAt (panel p u)+offset (panel p u) u
def reader := age (clock (panel p u)) (epoch u)

theorem begins : At ((code p).row u) (tip p u) u 1 := by
  intro i l
  have v : 0≤i+endAt (panel p u) := by
    unfold endAt panel packet
    rw [List.length_append,List.length_reverse]
    omega
  rw [installed,slide,setup,slide,tip,
    show i+(endAt (panel p u)+offset (panel p u) u)+ -offset (panel p u) u=
      i+endAt (panel p u) by omega,base,Clock.fixed _ _ _ v]
  exact named p u i l

theorem all (b : Int) (h : tip p u≤b) (w : Word) :
    Accepts ((code p).row u) b w ↔ w=u := accepts (begins p u) b h w

theorem fromWake (n : Nat) (w : Word) :
    let x := (code p).row u
    let s := tip p u+↑n
    Wake x s n ∧ (fits w (fun i => run x (n+i) s)=true ↔ w=u) := by
  refine ⟨wake (begins p u) n,?_⟩
  simp only [run_add]
  rw [computes]
  exact matchesAt (later (begins p u) n) w

theorem physical (n : Nat) (i : Int) :
    frame ((code p).row u) ((reader p u).P*n)
      (i+offset (panel p u) u)=(reader p u).row n i := by
  rw [installed,reader,aged]
  exact view (panel p u) u n i

theorem ongoing (k : Nat) (h : Queue.Flare.Focus.Path.live p (Weave.input u) (k+1)) :
    let c := reader p u
    let t := elapsed p (Weave.input u) k
    let s := state p (Weave.input u) k
    c.State s t ∧ c.parse (c.row t) (3*k) s.tape=true ∧
      ∃v,0<v ∧ (∀d,c.RawMove (Queue.Fast.shape p) (c.row t) d ↔ d=v) ∧
        t+v=elapsed p (Weave.input u) (k+1) ∧ c.State (CTS.next s) (t+v) :=
  Queue.Flare.Focus.Path.move (agedLoaded _ (epoch u) (loaded p u)) rfl h

end Rule30.Coupler.Badge
