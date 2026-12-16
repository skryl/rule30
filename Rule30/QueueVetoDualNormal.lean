import Rule30.QueueVetoDualBoard

/-! The leading two cells both carry the bit after the first tick.
All normal runs use the same stationary sensor and timing at each width. -/
namespace Rule30.QueueVeto.Frontier.Dual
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
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

theorem safety {x : Row} {n t : Nat} (h : Coupler.Panel (run x t) (hub n))
    (l : t≤date n) (a : run x t (origin n)=true) (v : Nat) :
    ¬Watched.alarm.fires (run x v) := by
  by_cases q : v<t
  · have m := Nat.lt_of_le_of_lt l (enough _)
    have z := (Copper.clean h.1 m)
    obtain ⟨_,_,_,e⟩ := z
    rw [atZero,show (0:Int)=hub n-41*↑(links n) by unfold hub;omega]
    exact e v q
  rw [show v=t+(v-t) by omega,run_add]
  exact silence h a _

variable (w : Word) (b : Bool)

theorem blank (t : Nat) (i : Int) (l : cut w.length≤i) (u : i< -2*↑t) :
    view w.length (clean w b) (signalAt w.length+t) i=false := by
  rw [exposed w b _ _ l]
  apply (advance (initial w b) t).1.1
  unfold lead;split <;> omega

theorem pair (t : Nat) (a : 0<t) (d : t≤flight w.length)
    (i : Int) (l : -2*↑t≤i) (h : i≤ -2*↑t+1) :
    view w.length (clean w b) (signalAt w.length+t) i=bit w b := by
  rw [exposed w b _ _ (by unfold cut;omega)]
  have p := advance (initial w b) t
  cases q : bit w b <;> rw [q] at p
  · exact p.1.1 _ (by change i<2-2*↑t;omega)
  rcases (show i=lead true-2*↑t ∨ i=lead true-2*↑t+1 by unfold lead;simp;omega) with g|g
  · exact (congrArg _ g).trans p.1.2
  exact (congrArg _ g).trans (p.2 a)

theorem output :
    Coupler.Panel (clean w b (date w.length)) (hub w.length) ∧
    clean w b (date w.length) (origin w.length)=bit w b := by
  obtain ⟨a,d⟩ := mount (fun _ => run_add ..) (tray w b)
  refine ⟨a,d.trans ?_⟩
  have p : 0<flight w.length := by
    have : 0<half w.length := Nat.two_pow_pos _
    unfold flight;omega
  rw [←clean,amount,timer,pair w b _ p (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega),
    pair w b _ p (Nat.le_refl _) _ (by unfold cut;omega) (by unfold cut;omega)]
  simp

theorem prior (t : Nat) (l : t<date w.length) :
    ¬Watched.alarm.fires (clean w b t) := by
  have p := (output w b).1
  unfold clean at p
  obtain ⟨_,_,_,e⟩ := Copper.clean p.1 (enough _)
  rw [atZero,show (0:Int)=hub w.length-41*↑(links w.length) by unfold hub;omega]
  exact e t l

theorem quiet (a : bit w b=true) (t : Nat) : ¬Watched.alarm.fires (clean w b t) := by
  obtain ⟨p,g⟩ := output w b
  exact safety p (Nat.le_refl _) (g.trans a) _

theorem rings (a : bit w b=false) :
    Watched.Control.First (boot w b) (report w.length) := by
  obtain ⟨p,g⟩ := output w b
  have z := ignition p (g.trans a)
  constructor
  · rw [report,run_add];exact z.1
  intro t l
  by_cases h : t<date w.length
  · exact prior w b _ h
  rw [show t=date w.length+(t-date w.length) by omega,run_add]
  exact z.2 _ (by unfold report at l;omega)

theorem heartbeat : Failed (clean w b) 0 ↔ bit w b=false := by
  obtain ⟨p,g⟩ := output w b
  unfold clean at *
  rw [show (0:Int)=hub w.length-41*↑(links w.length) by unfold hub;omega,
    Copper.inTime p (Copper.clean p.1 (enough _)),←show origin w.length=hub w.length+31 from rfl,g]

end Rule30.QueueVeto.Frontier.Dual
