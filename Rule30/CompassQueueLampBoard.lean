import Rule30.CompassQueueLampMark
import Rule30.CompassQueueSpliceRun

/-! Start the calibrated carrier at phase zero and install the
input by actual Rule 30 steps. This allows the full marked Queue
observer to run alongside a single selected local reading. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Pulse (Word)
open CTS (Program initial next)
open Plan (Target)
open Quad.Glider.Lamp (seen flash)
open Ruler (frame)

def startTime (p : Program) (v : Word) := (panel p).P*launch 0 v
def board (p : Program) (v : Word) (k u : Nat) :=
  run (mount (panel p) 0 k (launch 0 v+u)) (startTime p v)
def origin (p : Program) (v : Word) (k u : Nat) :=
  offset (panel p) k (launch 0 v+u)+↑(startTime p v)
def clock (p : Program) (v : Word) (k u : Nat) := splice p 0 k (launch 0 v+u)

theorem enabled (p : Program) (v : Word) (k u : Nat) : (clock p v k u).Enabled p :=
  ⟨rfl,rfl⟩

theorem installed (p : Program) (v : Word) (k u : Nat) :
    (clock p v k u).deck 0 v=fun i => board p v k u (i+origin p v k u) := by
  funext i
  change frame (view (panel p) 0 k (launch 0 v+u)) (startTime p v) i=_
  rw [view,moved,frame,board,origin,show i- -(offset (panel p) k (launch 0 v+u))+
    ↑(startTime p v)=i+(offset (panel p) k (launch 0 v+u)+↑(startTime p v)) by omega]

theorem observer (p : Target) (v : Word) (k u : Nat) :
    Halts next p.marked (initial p.prog v) ↔
      ∃ s, (clock p.prog v k u).Report p.prog.size (data p.prog).length p.mark.val s
        (fun i => board p.prog v k u (i+origin p.prog v k u)) := by
  rw [←installed]
  exact (clock p.prog v k u).marked (enabled ..) v

theorem wired (p : Program) (v : Word) (k u : Nat) :
    Armed (board p v k u) ((panel p).P*u) (count ((panel p).P*(launch 0 v+u))) := by
  have a := armed (panel p) 0 k (launch 0 v+u)
  constructor
  · rw [board,←run_add,startTime,←Nat.mul_add]
    exact a.contact
  have b := a.room
  rw [Nat.mul_add _ (launch 0 v) u] at b
  rw [Nat.mul_add _ (launch 0 v) u]
  omega

theorem tapped (p : Program) (v : Word) (k u : Nat) :
    let q := panel p
    run (board p v k u) (q.P*u) (cell (count (q.P*(launch 0 v+u))))=
      q.stream (launch 0 v+u) (q.tap k) := by
  dsimp only
  rw [board,←run_add,startTime,←Nat.mul_add,capture,Nat.zero_add]

def landing (p : Program) (v : Word) (u : Nat) :=
  let q := panel p
  arrival (q.P*u) (count (q.P*(launch 0 v+u)))

theorem signal (p : Program) (v : Word) (u j l : Nat) (w : Word)
    (h : launch 0 v+u=launch j w+skip j false+2^(j+2)*l) (t : Nat) :
    flash (board p v (j+1) u) t ↔
      landing p v u≤t ∧ (t-landing p v u)%17=1 ∧ w.head?=some true := by
  have r := (tapped p v (j+1) u)
  dsimp only at r
  rw [(wired ..).heard,r,←detects, sampled _ _ _ _ _ _ h]
  rfl

theorem command (p : Target) (v : Word) (u j l : Nat) (c : CTS.Config p.prog)
    (a : c.phase=Queue.phase p.prog j) (b : Queue.phase p.prog j=p.mark)
    (h : launch 0 v+u=launch j c.tape+skip j false+2^(j+2)*l) :
    seen (board p.prog v (j+1) u) ↔ p.marked c := by
  have r := tapped p.prog v (j+1) u
  dsimp only at r
  rw [(wired ..).detects,r,←detects,selected p _ _ _ _ _ (a.trans b) h]

theorem causal (p : Program) (v : Word) (k u : Nat) (y : Row)
    (same : ∀ i<cell (count ((panel p).P*(launch 0 v+u))),
      y i=run (board p v k u) ((panel p).P*u) i) :
    seen y ↔ y (cell (count ((panel p).P*(launch 0 v+u))))=true := by
  have h := wired p v k u
  have a : Armed y 0 (count ((panel p).P*(launch 0 v+u))) := by
    refine ⟨fun i hi => (same i hi).trans (h.contact i hi),by have := h.room;omega⟩
  exact a.detects

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
