import Rule30.CopperDuoReturn

/-! All four initial rows exclude the word on every earlier tick. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

private theorem absent (d : Nat) (h : d≤40) (t : Nat)
    (e : ∀ i : Int, -51≤i → i≤1 → run (Loop.translated anchor d) t (i-1)=stamp i) :
    False := by
  cases d with
  | succ d =>
    apply Loop.incompatible d (by omega) t
    intro i lo hi
    have u := e i lo hi
    rw [Loop.evolve,show i-1+↑(d+1:Nat)=i+↑d by omega] at u
    rw [Loop.evolve,u]
  | zero =>
    have z : ∀p : Fin 13, ¬∀i : Fin 16, ground p.val (i.val+1)=ground 11 i.val := by
      decide +kernel
    apply z ⟨(1+t)%13,by omega⟩
    intro i
    have u := e (0-↑i.val) (by omega) (by omega)
    rw [Loop.evolve,Int.natCast_zero,Int.add_zero,show (0:Int)-↑i.val-1=0-↑(i.val+1:Nat)
      by omega,Loop.anchorLower,stamp,Queue.Tower.Sentry.Canal.lower] at u
    simpa only [ground,field,Nat.mod_mod] using u

variable (q : Setup) (a b : Bool)

theorem waiting (t : Nat) (l : t+82<Loop.span q) : ¬Match (run (start q a b) t) := by
  intro m
  have z (i : Int) (lo : -51≤i) :
      run (Loop.start q true) t (i-1)=run (start q a b) t i := by
    rw [←lifted]
    exact light_cone (fun j h _ => (ahead q a b j (by rw [position];omega)).symm)
  by_cases j : t<Loop.entry q
  · have u := Loop.earlyBlank q true t (1-1) (by have := Loop.summit q;omega)
    rw [z 1 (by decide)] at u
    exact Bool.false_ne_true (u.symm.trans m.now.2)
  apply absent _ (Loop.limit q.k) (t-Loop.entry q)
  intro i lo hi
  have h : run (Loop.start q true) t (i-1)=run (Loop.medium q) (t-Loop.entry q) (i-1) := by
    conv => lhs;rw [show t=Loop.entry q+(t-Loop.entry q) by omega,run_add]
    exact light_cone (fun u s _ => Loop.exposed q true u (by
      rw [Loop.position,Loop.ray,Loop.date];omega))
  exact h.symm.trans ((z _ lo).trans (m i (by omega) (by omega)))

theorem launched (u : Nat) (i : Int) (l : -268≤i-↑u) :
    run (start q a b) (Loop.span q+u) i=run (plate q.k a b) u i := by
  rw [run_add]
  exact light_cone (fun j v _ => atRank q a b j (by omega))

theorem laterOff (u : Nat) (l : u<201) :
    ¬hit (run (start q a b) (Loop.span q+u)) (-41) := by
  rw [hit,launched q a b u _ (by omega),launched q a b u _ (by omega)]
  by_cases h : active a b
  · have g := blast (ready q.k a b) h
    exact (deliver g.1 g.2 1).1.2 u l
  have v : a=true ∧ b=true := by cases a <;> cases b <;> simp_all [active]
  rw [v.1,v.2]
  exact shut (ready q.k true true) 1 u

theorem before (t : Nat) (l : t≤Loop.span q) : ¬Match (run (start q a b) t) := by
  intro m
  by_cases e : t+82<Loop.span q
  · exact waiting q a b t e m
  have s := m.later
  rw [←run_add,show t+129=Loop.span q+(t+129-Loop.span q) by omega] at s
  exact laterOff q a b _ (by omega) s

end Rule30.Copper.Duo
