import Rule30.CopperFlagDetector

/-! Until the final approach, a shifted quiet wall excludes every earlier match.
The three-link witness covers the last 327 ticks. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
open QueueVeto.Generated (stamp)

private def shift (r : Nat) := if (30+r)%41=0 then 30+r+128 else 30+r

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem distinguish : ∀ d : Fin 128, ∀ p : Fin 13,
    ¬∀i : Fin 12, ground p.val i.val=ground 11 (shift d.val+i.val) := by
  decide +kernel

variable (q : Setup) (b : Bool)

theorem waiting (t : Nat) (l : t+327<span q) : ¬Match (run (start q b) t) := by
  intro m
  by_cases j : t≤entry q
  · have u := earlyBlank q b t 1 (by unfold roof;have := offsetRange q.k;omega)
    exact Bool.false_ne_true (u.symm.trans m.now.2)
  let d := (128-(49+distance q.k)%128)%128
  apply distinguish ⟨d,by unfold d;omega⟩ ⟨(t-entry q)%13,by omega⟩
  intro i
  have r : shift d=offset q.k := rfl
  let y : Int := 0-↑(offset q.k+i.val:Nat)
  have z : run (start q b) t y=run (medium q.k) (t-entry q) y := by
    conv => lhs;rw [show t=entry q+(t-entry q) by omega,run_add]
    exact light_cone (fun u s _ => exposed q b u (by
      rw [position,pin];unfold y at s;have := offsetRange q.k;omega))
  have x := m y (by unfold y;have := offsetRange q.k;omega) (by unfold y;omega)
  rw [z,medium,evolve,show y+↑(offset q.k)=0-↑i.val by unfold y;omega,
    anchorLower,stamp,show y=0-↑(offset q.k+i.val:Nat) from rfl,
    Queue.Tower.Sentry.Canal.lower] at x
  rw [r]
  simpa only [ground,field,Nat.mod_mod] using x

theorem launched (u : Nat) (i : Int) (l : -668≤i-↑u) :
    run (start q b) (span q+u) i=run (plate q.k b) u i := by
  rw [run_add]
  exact light_cone (fun j v _ => atRank q b j (by omega))

theorem downstream (u : Nat) (l : u<459) : ¬hit (run (start q b) (span q+u)) (-123) := by
  rw [hit,launched q b u _ (by omega),launched q b u _ (by omega)]
  cases b with
  | false => exact (deliver (goes q.k).1 (goes q.k).2 3).1.2 u l
  | true => exact stays q.k 3 u

theorem before (t : Nat) (l : t≤span q) : ¬Match (run (start q b) t) := by
  intro m
  by_cases a : t+327<span q
  · exact waiting q b t a m
  have s := m.later
  rw [←run_add,show t+387=span q+(t+387-span q) by omega] at s
  exact downstream q b _ (by omega) s

end Rule30.Copper.Flag
