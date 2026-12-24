import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteResult

/-!
A first differing position observed at one common pair of dates is exactly the same address as in the serial search.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T t d : Nat}

/-- The native replay records complete pairs of rows once a requested
prefix has settled. It need not fix the taps before launching. -/
theorem observed (h : Drifted x o T) (m : Nat) (a : 0<d)
    (l : due T (period m) d≤t)
    (u : ∀i : Nat,i<d → rail x o (t+period m) i=rail x o t i)
    (v : rail x o (t+period m) d≠rail x o t d) :
    d=address x o T m := by
  have y := taps h m
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 1 n] at *
  have e : Prefix x o (due T (period m) n) (period m) n := by
    refine checked h (p:=period m) (Nat.pow_pos (by decide))
      (by rw [interval];omega) n (t:=t) (Nat.le_trans (earlier (Nat.le_succ _)) l) ?_
    intro i _ w
    rw [changed,u i (by omega)]
    simp
  by_cases z : address x o T m<n+1
  · have f := (y.2.2.2 t (Nat.le_trans (earlier (Nat.le_of_lt z)) l)).1
    rw [u _ z] at f
    cases g : rail x o t (address x o T m) <;> simp [g] at f
  by_cases k : n+1<address x o T m
  · rcases two (d:=↑(n+1 : Nat)) (e _ (by omega) (by omega))
        (e _ (by omega) (by omega)) (Nat.pow_pos (by decide)) with q|q
    · rw [progress] at l
      exact False.elim (v (q t l))
    have b := (q _ (show due T (period m) n+period m≤
        due T (period m) (address x o T m) by
          rw [←progress];exact earlier (Nat.le_of_lt k))).1
    rw [y.2.2.1 _ k _ (Nat.le_refl _)] at b
    simp at b
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write
