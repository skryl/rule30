import Rule30.PentaEqualLateSource

/-! Use the pair of echoes numbered 8n and 8n+1. The unedited
trajectory performs no interventions at any time. All trials have
one fixed detector at site 2, monitored from initialization. -/
namespace Rule30.Penta.Equal.Retry.Late
open Rotor.Front.Pair.Compass
open Queue.Flare
open Bridge (q stepSize)
open Echo.Delay (spread offset Repeats)
open Pin.Passage (Verdict pair)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 500000
variable {x y w b : Bool}

theorem plain (x y : Bool) :
    Pin.Port (run (Retry.row x y) 165904) (Pin.place 165904) := by
  have g := Pin.cover (Tidepool.input (data x y)) 165904 6
  rw [←Tidepool.constructed _ openAt] at g
  exact g

theorem aperture (n : Nat) (x y : Bool) :
    Pin.Port (run (row n x y) (wait n+165904)) (Pin.place 165904+spread (wait n)) :=
  (recurs n x y).port (plain x y)

theorem west (n : Nat) (x y : Bool) (j : Int) (h : j<200) :
    row n x y j=Queue.Flare.bit (38+j) := by
  have g := Back.past (aperture n x y).1
  have a : Pin.place 165904=5309137 := by decide +kernel
  rw [a] at g
  rw [g j (by unfold spread;omega)]
  apply same
  unfold spread
  omega

theorem corresponding (x y w b : Bool) :
    run (Echo.panel (data x y) 165904 (issue x y) 2048 (lag x y) (sourceSite x y) w b)
      (165904-(issue x y+2048+lag x y))=
    run (release x y w b) (165904-(issue x y+2048)) := by
  have l := (ready x y).timely
  rw [Echo.panel,Echo.later,←run_add,
    show lag x y+(165904-(issue x y+2048+lag x y))=165904-(issue x y+2048) by omega]
  rfl

theorem port (x y w b : Bool) :
    Pin.Port (run (release x y w b) (165904-(issue x y+2048))) (Pin.place 165904) := by
  rw [←corresponding]
  exact (ready x y).port _ _ _

theorem reply (x y w b : Bool) (l : (x || y)=true ∨ (w=true ∧ b=true)) :
    run (release x y w b) (165904-(issue x y+2048)) (Pin.place 165904)=truth x y w b := by
  rw [←corresponding,(ready x y).read]
  have e := Match.Tide.echoResult (data x y) (lane x y) w b
    (a:=sourceSite x y) (ready x y) (by decide)
  dsimp only [TideKernel.Echo.period] at e
  rw [readings x y w b l] at e
  exact e

def date (n : Nat) (x y : Bool) := wait n+issue x y
def site (n : Nat) (x y : Bool) := whereAt x y+spread (wait n)
def due (n : Nat) := 10784175+wait n+2*(spread (wait n)).toNat

def trial (n : Nat) (x y w b : Bool) :=
  Echo.film (row n x y) (date n x y) 2048 (site n x y) w b

theorem arrive (n : Nat) (h : (x || y)=true) (m : Nat) :
    run (row n x y) (date n x y+2048*m) (site n x y+↑(2048*m:Nat))=true := by
  have e := echoes n h (8*n+m)
  rw [date,site,show wait n+issue x y+2048*m=issue x y+2048*(8*n+m) by unfold wait;omega,
    show whereAt x y+spread (wait n)+↑(2048*m:Nat)=
      whereAt x y+↑(2048*(8*n+m):Nat)+offset (wait n) by unfold Echo.Delay.offset wait;omega]
  exact e

theorem report (n : Nat) (x y w b : Bool) (l : (x || y)=true ∨ (w=true ∧ b=true)) :
    Verdict (trial n x y w b) (truth x y w b) (due n) := by
  have g := port x y w b
  unfold release at g
  have k := (ready x y).timely
  have p := (recurs n x y).verdict (by omega : issue x y+2048≤165904)
    (Pin.ready _) (plain x y) g
  have r := reply x y w b l
  unfold release at r
  have a : Pin.place 165904=5309137 := by decide +kernel
  rw [r,show wait n+165904+2*(Pin.place 165904+spread (wait n)).toNat-3=due n by
    rw [a];unfold due spread;omega] at p
  exact p

theorem ordinary (n : Nat) (x y : Bool) :
    Verdict (fun t => run (row n x y) t 2) (x==y) (due n) := by
  have g := report n x y true true (.inr ⟨rfl,rfl⟩)
  rw [trial,Echo.unedited] at g
  exact g

theorem exact (n : Nat) (x y : Bool) :
    (∃t,pair (fun u => run (row n x y) u 2) t) ↔ Halts CTS.next CTS.halted (initial x y) := by
  rw [(ordinary n x y).detects,equal];simp

theorem delivered (n : Nat) (h : (x || y)=true) (d : (w || b)=true) :
    (∃t,pair (trial n x y w b) t) ↔ Halts CTS.next CTS.halted (initial x y) := by
  rw [(report n x y w b (.inl h)).detects,equal,truth,if_pos d];simp

theorem bothLost (n : Nat) (h : (x || y)=true) :
    (∃t,pair (trial n x y false false) t) ↔ ¬Halts CTS.next CTS.halted (initial x y) := by
  rw [(report n x y false false (.inl h)).detects,equal];simp [truth]

end Rule30.Penta.Equal.Retry.Late
