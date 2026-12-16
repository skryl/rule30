import Rule30.CopperGuardBeaconReplay

/-!
Arbitrarily long, arbitrarily late, completely parsed false
approaches to the terminal head pattern. They obey every local
Move check in the approach and admit no continuation at its
end. What they lack is the chain from the actual initial row.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program halted)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live)
open GuardSentinel (input socket key)

variable (p : Program) (w : Word)

def appearance (u v : Nat) :=
  on p w u ∧ Travel p w u 12 v ∧ on p w v ∧ (∀ d, ¬edge p w v d) ∧
  ∀ n t,0<n → n<12 → Travel p w u n t → ¬on p w t

theorem ending {k u v : Nat} (h : Pair p w k u v) (d : Nat) : ¬edge p w v d := by
  intro m
  have a := Visit.step h.2.2.1 m
  have := last p w h.2.2.1 (final p w h) a
  omega

theorem determined {x : Word} {r j n t u : Nat}
    (f : alignedStart p w x r) (a : Visit p x (j+n) t)
    (g : Travel p w (replica p w x r j) n u) : u=replica p w x r (j+n) := by
  induction g generalizing t with
  | zero => rfl
  | @step n v d b e ih =>
    have h := (authentic p x a).1
    have l := trace p x (j+n) (fun k z => h k (by omega))
    obtain ⟨m,_,o,c⟩ := replicaEdge p w x (j:=j+n) f a
    obtain rfl := ih l
    rw [(o d).mp e]
    exact c

theorem appearanceOf {x : Word} {r k u v : Nat} (f : alignedStart p w x r)
    (a : Pair p x k u v) :
    appearance p w (replica p w x r k) (replica p w x r (k+12)) := by
  obtain ⟨g,e,h,b⟩ := a
  refine ⟨(replicaRow p w x f g).2.2.mpr ((raisedIff p x g).mpr e),
    replicaPath p w x f h,(replicaRow p w x f h).2.2.mpr ((raisedIff p x h).mpr b),
    replicaHalt p w x h (ending p x ⟨g,e,h,b⟩) _,?_⟩
  intro n t l z c d
  have a := (authentic p x h).1
  have j := trace p x (k+n) (fun i q => a i (by omega))
  rw [determined p w f j c] at d
  have r := (raisedIff p x j).mp ((replicaRow p w x f j).2.2.mp d)
  exact silentGap p x ⟨g,e,h,b⟩ (by omega) (by omega) j r

theorem offChain (limit : Nat) :
    ∃ m,limit≤m ∧ ∀ u v,m<u → appearance p w u v → ¬Reach p w u := by
  by_cases a : ∃ u v,matchAt p w u v
  · obtain ⟨u,v,h⟩ := a
    refine ⟨limit+u,by omega,?_⟩
    intro l r f b g
    have eq := (uniqueMatch p w h (show matchAt p w l r from ⟨g,b.1,b.2.1,b.2.2.1⟩)).1
    omega
  exact ⟨limit,Nat.le_refl _,fun u v _ b g => a ⟨u,v,g,b.1,b.2.1,b.2.2.1⟩⟩

theorem drain (n : Nat) (z : CTS.Config p) (h : z.tape=GuardFork.zeros n) :
    halted (Siren.after z n) := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [GuardFork.zeros,List.replicate_succ] at h
    apply ih (CTS.next z)
    simp [CTS.next,h,GuardFork.zeros]

theorem emptyAt (n : Nat) :
    live p (GuardFork.zeros n) n ∧ halted (state p (GuardFork.zeros n) n) := by
  refine ⟨fun i l => GuardFork.survives (CTS.initial p (GuardFork.zeros n)) i ?_,
    drain p n (CTS.initial p (GuardFork.zeros n)) rfl⟩
  simpa [CTS.initial,GuardFork.zeros] using l

end Rule30.Copper.GuardBeacon
