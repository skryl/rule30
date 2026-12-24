import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWriteFaceToffoli

/-!
An exact early address certificate uses just three rows. If the preceding lanes agree over the first period and this lane still differs over the second period, it is the chosen tap.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T t p n d : Nat}

theorem agreement (h : Drifted x o T) (u : T≤t) (m : p%4=0)
    (a : ∀i : Nat,i≤n → rail x o (t+p) i=rail x o t i) :
    Prefix x o t p n := by
  induction n with
  | zero =>
    obtain ⟨w,v⟩ := start h p m
    intro i b e
    rcases (show i= -1 ∨ i=0 by omega) with rfl|rfl
    · exact delay w u
    exact delay v u
  | succ n ih =>
    have w := ih (fun i k => a i (by omega))
    intro i b e
    by_cases z : i≤↑n
    · exact w i b z
    apply same (w _ (by omega) (by omega)) (w _ (by omega) (by omega)) (Nat.le_refl _)
    rw [changed,show i=↑(n+1 : Nat) by omega,a _ (Nat.le_refl _)]
    simp

theorem early (h : Drifted x o T) (u : T≤t) (m : Nat) (a : 0<d)
    (l : ∀i : Nat,i<d → rail x o (t+period m) i=rail x o t i)
    (v : rail x o (t+period m+period m) d≠rail x o (t+period m) d) :
    d=address x o T m := by
  have e := taps h m
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 1 k] at *
  have g := agreement (p:=period m) (n:=k) h u (by rw [interval];omega)
    (fun i b => l i (by omega))
  have y : Toggle x o (↑(k+1 : Nat)) (t+period m) (period m) := by
    rcases two (d:=↑(k+1 : Nat)) (g _ (by omega) (by omega))
        (g _ (by omega) (by omega)) (Nat.pow_pos (by decide)) with q|q
    · exact False.elim (v (q _ (Nat.le_refl _)))
    exact q
  let s := t+period m+readyAt x o T m
  have b : due T (period m) (address x o T m)≤s := by unfold s readyAt;omega
  have w : t+period m≤s := by unfold s;omega
  by_cases z : k+1<address x o T m
  · have f := disjoint y w
    rw [changed,e.2.2.1 _ z s b] at f
    simp at f
  by_cases z' : address x o T m<k+1
  · have f := disjoint e.2.2.2 b
    rw [changed,g (address x o T m) (by omega) (by omega) s (by omega)] at f
    simp at f
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Write.Face
