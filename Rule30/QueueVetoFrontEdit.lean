import Rule30.QueueVetoFrontSimulation

/-! Hold the same stationary detector through a diagnostic.
One changed incoming cell cannot alter earlier reports.
If it flips the contact then the entire verdict reverses. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (p : Route) (w : Word) (b : Bool)

def aim (s : Nat) := origin w.length+↑((p w b).tick-s)
def trial (s t : Nat) := if t<s then run (start p w b) t else
  run (Copper.flip (run (start p w b) s) (aim p w b s)) (t-s)

theorem unaltered {s t : Nat} (l : s≤(p w b).tick) (a : t≤(p w b).tick)
    (i : Int) (e : i<origin w.length) :
    trial p w b s t i=run (start p w b) t i := by
  rw [trial]
  split
  · rfl
  rename_i h
  conv => rhs;rw [show t=s+(t-s) by omega,run_add]
  apply light_cone
  intro j _ hi
  rw [Copper.flip,if_neg (by unfold aim;omega)]

theorem unchanged {s t : Nat} (l : s≤(p w b).tick) (a : t<(p w b).tick) :
    ¬Watched.alarm.fires (trial p w b s t) := by
  have g := prior p w b t a
  rw [atZero,hit] at g ⊢
  have h : (1:Int)<origin w.length := by unfold origin;omega
  rwa [unaltered p w b l (Nat.le_of_lt a) 0 (by omega),
    unaltered p w b l (Nat.le_of_lt a) (0+1) (by omega)]

theorem later {s : Nat} (l : s≤(p w b).tick) (t : Nat) :
    trial p w b s ((p w b).tick+t)=run (trial p w b s (p w b).tick) t := by
  rw [trial,trial,if_neg (by omega),if_neg (by omega),←run_add,
    show (p w b).tick+t-s=(p w b).tick-s+t by omega]

def Reversed (s : Nat) :=
  (bit w b=false → ∀ t, ¬Watched.alarm.fires (trial p w b s t)) ∧
  (bit w b=true →
    Watched.alarm.fires (trial p w b s (report p w b)) ∧
    ∀ t<report p w b, ¬Watched.alarm.fires (trial p w b s t))

theorem reverse {s : Nat} (l : s≤(p w b).tick)
    (g : trial p w b s (p w b).tick (origin w.length)= !bit w b) :
    Reversed p w b s := by
  have a : Coupler.Panel (trial p w b s (p w b).tick) (hub w.length) :=
    (panel ..).free (fun i h => unaltered p w b l (Nat.le_refl _) i h)
  constructor
  · intro u t
    by_cases f : t<(p w b).tick
    · exact unchanged p w b l f
    rw [show t=(p w b).tick+(t-(p w b).tick) by omega,later p w b l]
    exact silence a (by rw [g,u];rfl) _
  intro u
  have r := ignition a (by rw [g,u];rfl)
  constructor
  · rw [report,later p w b l]
    exact r.1
  intro t m
  by_cases f : t<(p w b).tick
  · exact unchanged p w b l f
  rw [show t=(p w b).tick+(t-(p w b).tick) by omega,later p w b l]
  exact r.2 _ (by unfold report at m;omega)

theorem veto : Reversed p w b (p w b).tick := by
  apply reverse _ _ _ (Nat.le_refl _)
  rw [trial,if_neg (by omega),Nat.sub_self,run,Copper.flip,if_pos (by simp [aim]),←contact,value]

end Rule30.QueueVeto.Frontier
