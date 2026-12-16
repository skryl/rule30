import Rule30.CopperLoopContact

/-! The reference clock shifted up to forty sites cannot mimic the
receiver. Twelve cells distinguish every nonzero shift at every
clock phase. The last eighty-two ticks use the downstream test. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
private theorem distinguish : ∀ d : Fin 40, ∀ p : Fin 13,
    ¬∀i : Fin 12, ground p.val i.val=ground 11 (d.val+1+i.val) := by
  decide +kernel

theorem incompatible (d : Nat) (h : d≤40) (t : Nat)
    (e : ∀ i : Int, -51≤i → i≤1 → run (translated anchor d) t i=stamp i) : False := by
  cases d with
  | zero =>
    have x := e 0 (by decide) (by decide)
    have y := e 1 (by decide) (by decide)
    rw [evolve,Int.natCast_zero,Int.add_zero] at x y
    apply calm 0 t
    change run anchor t 0=false ∧ run anchor t 1=true
    rw [x,y];decide +kernel
  | succ d =>
    apply distinguish ⟨d,by omega⟩ ⟨(1+t)%13,by omega⟩
    intro i
    have x := e (0-↑(d+1+i.val:Nat)) (by omega) (by omega)
    rw [evolve,show (0:Int)-↑(d+1+i.val:Nat)+↑(d+1:Nat)=0-↑i.val by omega,
      anchorLower,stamp,Queue.Tower.Sentry.Canal.lower] at x
    simpa only [ground,field,Nat.mod_mod] using x

variable (q : Setup) (b : Bool)

theorem waiting (t : Nat) (l : t+82<date q) : ¬Match (run (start q b) t) := by
  intro m
  by_cases j : t≤entry q
  · exact Bool.false_ne_true ((earlyBlank q b t 1 (by have := summit q;omega)).symm.trans m.now.2)
  apply incompatible _ (limit q.k) (t-entry q)
  intro i lo hi
  have z : run (start q b) t i=run (medium q) (t-entry q) i := by
    conv => lhs;rw [show t=entry q+(t-entry q) by omega,run_add]
    exact light_cone (fun u s _ => exposed q b u (by rw [position,ray];omega))
  exact z.symm.trans (m i (by omega) (by omega))

theorem launched (u : Nat) (i : Int) (l : -268≤i-↑u) :
    run (start q b) (date q+u) i=run (plate q.k b) u i := by
  rw [run_add]
  exact light_cone (fun j v _ => atRank q b j (by omega))

theorem downstream (u : Nat) (l : u<201) : ¬hit (run (start q b) (date q+u)) (-41) := by
  rw [hit,launched q b u _ (by omega),launched q b u _ (by omega)]
  cases b with
  | false => exact (deliver (send q.k).1 (send q.k).2 1).1.2 u l
  | true => exact quiet q.k 1 u

theorem before (t : Nat) (l : t≤date q) : ¬Match (run (start q b) t) := by
  intro m
  by_cases a : t+82<date q
  · exact waiting q b t a m
  have s := m.later
  rw [←run_add,show t+129=date q+(t+129-date q) by omega] at s
  exact downstream q b _ (by omega) s

end Rule30.Copper.Loop
