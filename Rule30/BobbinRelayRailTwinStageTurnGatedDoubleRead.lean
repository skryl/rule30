import Rule30.BobbinRelayRailTwinStageTurnGatedDoublePass

/-!
Both branches expose the same trit of each rear period. The fast
measurement uses inverse scans. Its ordinary Rule 30 equivalent
uses a fixed sequence of exponential dates for each input square.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def frontTime (r : Nat) := 313+15*r
def rearTime (d r : Nat) := 313+date (d+15*r) (15*r+357)
def readAt (y : Row) (t : Nat) := Rule30.run y t (↑t+1)

variable {x : Tape} {n i j k r d : Nat} {a b : Bool} {f : Program}

theorem terminal (h : At x (n+1) (train pulse (marker b) j)) (l : r≤j) :
    passes x (15*r+12) n=(r==j) := by
  have peek {x : Tape} {u : Trace} (g : At x (n+1) u) {q : Carry}
      (e : u=u.take 11++q::u.drop 12) :
      passes x (u.take 11).length.succ n=q.bit := by
    rw [e] at g
    have z := (At.take (a:=u.take 11) (b:=q::u.drop 12) g).2
    exact congrArg Carry.bit (show state (passes x (u.take 11).length) (n+1)=q from
      (List.cons.inj z).1)
  induction r generalizing x j with
  | zero =>
    cases j with
    | zero =>
      change At x (n+1) (marker b) at h
      cases b <;> exact peek h (q:=hot) rfl
    | succ j =>
      have g := (At.take (a:=pulse) (b:=train pulse (marker b) j) h).1
      exact peek g (q:=cold) rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      have g := (At.take (a:=pulse) (b:=train pulse (marker b) j) h).2
      rw [show pulse.length=15 by rfl] at g
      rw [show 15*(r+1)+12=15+(15*r+12) by omega,passes_add,ih g (by omega)]
      simp

theorem sampleAt (x : Tape) (n t : Nat) :
    readAt (config x n) t=steps x t (n+406) := by
  rw [readAt,translate,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

theorem exponential (h : 357≤d) (r : Nat) :
    rearTime d r=2^(d+15*r)-(15*r+44) := by
  have e := Nat.lt_two_pow_self (n:=d+15*r)
  unfold rearTime date
  omega

namespace Loaded

theorem readFront (p : Loaded x n i j a (stock f 0)) (l : r≤i) :
    readAt (config x n) (Double.frontTime r)=(r != i) := by
  rw [sampleAt,Double.frontTime]
  have h := (p.physical (k:=0) (by intro k hk;omega)).1 r l
  change steps x (313+15*r) (n+407-1)=_ at h
  rw [show n+407-1=n+406 by omega] at h
  exact h

theorem inverse (p : Loaded x n i j a (stock f 0)) (l : r≤j) :
    passes (steps x 313) (15*r+357) (n+406)=(r==j) := by
  have e := terminal (n:=n+406) (r:=r+23) p.both.1.backward (by omega)
  rw [show 15*(r+23)+12=15*r+357 by omega] at e
  simpa using e

theorem readRear (p : Loaded x n i j a (stock f 0)) (l : r≤j) (u : n+407≤d) :
    readAt (config x n) (rearTime d r)=(r==j) := by
  rw [sampleAt,rearTime,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact p.inverse l

end Loaded

namespace Grid

open Rear.Grid

def budget (N : Nat) := 1707+315000*N

theorem sized {N : Nat} (u : i≤N) (v : j≤N) :
    Rear.Grid.width N i j+407≤budget N := by
  unfold Rear.Grid.width last Stage.ray pre post budget
  omega

theorem shared {N : Nat} (u : i≤N) (v : j≤N) (f : Program) :
    let y := initial N i j f
    (∀r≤Rear.Grid.count N i,readAt y (Double.frontTime r)=(r != Rear.Grid.count N i)) ∧
    (∀r≤110*j,readAt y (rearTime (budget N) r)=(r==110*j)) := by
  have h := square u v f
  exact ⟨fun _ l => h.readFront l,fun _ l => h.readRear l (sized u v)⟩

end Grid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
