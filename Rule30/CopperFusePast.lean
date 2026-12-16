import Rule30.CopperFuseReturn

/-! The unchanged upper rays rule out a premature packet. Near the
contact, every apparent packet would force a premature third relay. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
open QueueVeto.Generated (stamp)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 12000000 in
private theorem distinguish : ∀d : Fin 128, ∀p : Fin 13,
    let r := 30+d.val
    let j := if r%41=0 then r+128 else r
    ¬∀i : Fin 12, ground p.val i.val=ground 11 (j+i.val) := by
  decide +kernel

variable (q : Setup) (a b : Bool)

theorem waiting (t : Nat) (l : t+327<span q) : ¬Match (run (start q a b) t) := by
  intro m
  have g (i : Int) (h : -296≤i) :
      run (start q a b) t i=run (Flag.start q true) t i :=
    light_cone (fun j u _ => upright q a b j (by unfold Flag.pin;omega))
  by_cases j : t≤entry q
  · have u := Flag.earlyBlank q true t 1
      (by unfold Flag.roof;have := Flag.offsetRange q.k;omega)
    exact Bool.false_ne_true (u.symm.trans ((g 1 (by decide)).symm.trans m.now.2))
  let d := (128-(49+Flag.distance q.k)%128)%128
  apply distinguish ⟨d,by unfold d;omega⟩ ⟨(t-entry q)%13,by omega⟩
  intro i
  let y : Int := 0-↑(offset q.k+i.val:Nat)
  have v : -296≤y := by unfold y;have := Flag.offsetRange q.k;omega
  have z : run (Flag.start q true) t y=run (medium q.k) (t-entry q) y := by
    conv => lhs;rw [show t=entry q+(t-entry q) by omega,run_add]
    exact light_cone (fun u s _ => Flag.exposed q true u (by rw [Flag.position,Flag.pin];omega))
  have x := m y (by omega) (by unfold y;omega)
  rw [g _ v,z,Flag.medium,Loop.evolve,show y+↑(offset q.k)=0-↑i.val by unfold y;omega,
    Flag.anchorLower,stamp,show y=0-↑(offset q.k+i.val:Nat) from rfl,
    Queue.Tower.Sentry.Canal.lower] at x
  change ground ((t-entry q)%13) i.val=ground 11 (offset q.k+i.val)
  simpa only [ground,field,Nat.mod_mod] using x

variable (m : 2^600∣q.w)
include m

theorem launched (u : Nat) (i : Int) (l : -1268≤i-↑u) :
    run (start q a b) (span q+u) i=run (plate q.k a b) u i := by
  rw [run_add]
  exact light_cone (fun j v _ => atRank q a b j (by omega) m)

theorem downstream (u : Nat) (l : u<461) :
    ¬hit (run (start q a b) (span q+u)) (-123) := by
  rw [hit,launched q a b m u _ (by omega),launched q a b m u _ (by omega)]
  by_cases p : active a b
  · exact (deliver (signal q.k a b p).1 (signal q.k a b p).2 3).1.2 u l
  obtain ⟨rfl,rfl⟩ := negative p
  exact shut q.k 3 u

theorem before (t : Nat) (l : t≤span q) : ¬Match (run (start q a b) t) := by
  intro h
  by_cases e : t+327<span q
  · exact waiting q a b t e h
  have s := h.later
  rw [←run_add,show t+387=span q+(t+387-span q) by omega] at s
  exact downstream q a b m _ (by omega) s

end Rule30.Copper.Fuse
