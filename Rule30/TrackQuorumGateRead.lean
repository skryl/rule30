import Rule30.TrackQuorumGateDates

/-! The address visits each calibrated rank once. The last
appointment uses the complementary half of its physical cycle. -/
namespace Rule30.TrackQuorum.Gate
open Rotor.Front.Pair.Compass
open Queue (panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def site (p : CTS.Program) (n r u : Nat) : Int :=
  (if assigned p n r u then (panel p).tap (number p n u) else Queue.stop p+1)+u

def trace (p : CTS.Program) (n r s u : Nat) :=
  run ((panel p).stream s) u (site p n r u)

def coord (p : CTS.Program) (n r : Nat) :=
  Phase.sample (panel p) (fun _ => delay n r)

theorem blank (p : CTS.Program) (n r s u : Nat) (h : ¬assigned p n r u) :
    trace p n r s u=false := by
  rw [trace,site,if_neg h]
  have b : ∀i>Queue.stop p,(panel p).e.seed i=false := HeadSplit.above _ _
  have a : ∀i>Queue.stop p,(panel p).stream s i=false := by
    intro i e
    rw [(panel p).fromSeed]
    exact (Pulse.dark b _).2 _ e
  exact (Pulse.dark a u).2 _ (by omega)

theorem probe (p : CTS.Program) (n r s i : Nat) (h : i≤n) :
    trace p n r s (date p n r i) =
      if i=n then !(coord p n r s i) else coord p n r s i := by
  have g : assigned p n r (date p n r i) := by rw [assigned,slot];exact ⟨h,rfl⟩
  rw [trace,site,if_pos g,slot]
  obtain ⟨m,e⟩ := phase p n r i
  rw [e]
  change (panel p).after ((panel p).stream s) (shift n r i+2^(n+1)*m) ((panel p).tap i)=_
  rw [(panel p).clock,←Nat.add_assoc,
    (panel p).periodic _ _ m _ ((panel p).decreasing (Nat.lt_succ_of_le h))]
  change Phase.bit (panel p) i (s+shift n r i)=_
  unfold shift
  split
  · subst i;rw [←Nat.add_assoc,Phase.flip];rfl
  rfl

theorem unary (p : CTS.Program) (n r : Nat) :
    TwoState.Reads (coord p n r) (trace p n r) := by
  intro u
  refine ⟨number p n u,fun x y h => ?_⟩
  dsimp only
  by_cases a : assigned p n r u
  · rw [a.2,probe _ _ _ _ _ a.1,probe _ _ _ _ _ a.1,h]
  rw [blank _ _ _ _ _ a,blank _ _ _ _ _ a]

theorem zeroCoord (p : CTS.Program) (n r s : Nat) :
    (∀i,i<n+1 → coord p n r s i=false) ↔ s%2^(n+1)=r%2^(n+1) := by
  have a := Phase.translated (2^(n+1)) s (r%2^(n+1)) 0
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  rw [Nat.add_zero] at a
  have b := Phase.sameMod (panel p) (fun _ => 0) (n+1) (s+delay n r) 0
  have z (i : Nat) : Phase.bit (panel p) i 0=false := by
    have v := (panel p).active i 0
    rw [Nat.mul_zero] at v
    exact v
  simp only [Phase.sample,Nat.add_zero,Nat.zero_mod,z] at b
  exact b.trans a

end Rule30.TrackQuorum.Gate
