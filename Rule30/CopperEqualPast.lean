import Rule30.CopperEqualContact

/-! All-time early exclusion, including the extra tick after contact. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)

variable (q : Setup) (b : Bool)

theorem waiting (u : Nat) (l : u+82<Loop.span q) : ¬Match (run (start q b) u) := by
  intro m
  let t := u+1
  have g : t+82<Loop.date q := by unfold t Loop.date;omega
  have z (i : Int) (lo : -51≤i) : run (Loop.start q true) t i=run (start q b) u i := by
    rw [show t=1+u by unfold t;omega,run_add]
    exact light_cone (fun j h _ => (ahead q b j (by rw [position];omega)).symm)
  by_cases j : t≤Loop.entry q
  · have a := Loop.earlyBlank q true t 1 (by have := Loop.summit q;omega)
    rw [z 1 (by decide)] at a
    exact Bool.false_ne_true (a.symm.trans m.now.2)
  apply Loop.incompatible _ (Loop.limit q.k) (t-Loop.entry q)
  intro i lo hi
  have h : run (Loop.start q true) t i=run (Loop.medium q) (t-Loop.entry q) i := by
    conv => lhs;rw [show t=Loop.entry q+(t-Loop.entry q) by omega,run_add]
    exact light_cone (fun u s _ => Loop.exposed q true u (by
      rw [Loop.position,Loop.ray];omega))
  exact h.symm.trans ((z _ lo).trans (m i (by omega) (by omega)))

theorem launched (u : Nat) (i : Int) (l : -268≤i-↑u) :
    run (start q false) (Loop.span q+u) i=run (Loop.plate q.k false) u i := by
  rw [run_add]
  exact light_cone (fun j v _ => atRank q j (by omega))

theorem downstream (u : Nat) (l : u<201) :
    ¬hit (run (start q b) (Loop.span q+u)) (-41) := by
  cases b with
  | false =>
    rw [hit,launched q u _ (by omega),launched q u _ (by omega)]
    exact (deliver (Loop.send q.k).1 (Loop.send q.k).2 1).1.2 u l
  | true =>
    rw [idle,run_add,restored]
    exact Loop.suppress q.k 1 u

theorem before (t : Nat) (l : t≤Loop.span q) : ¬Match (run (start q b) t) := by
  intro m
  by_cases a : t+82<Loop.span q
  · exact waiting q b t a m
  have s := m.later
  rw [←run_add,show t+129=Loop.span q+(t+129-Loop.span q) by omega] at s
  exact downstream q b _ (by omega) s

end Rule30.Copper.Equal
