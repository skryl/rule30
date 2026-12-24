import Rule30.QueueDialCutGap

/-! At a low command, the next packet sequences after two distinct
cuts agree through the earlier return and for nearly another whole
interval beyond it. Only one sequence reaches an actual appointment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
open Pulse (Word)
open Tint (power)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable (p : CTS.Program) (w : Word)

theorem middle (n k l : Nat) (live : flow p w n≠[]) (kl : k<l) (ln : l<n) :
    Tint.output p w (cut p w n l+delay p w k)=some (0,false) := by
  have a : power p w (3*k+1)∣cut p w n l :=
    Nat.dvd_trans (divides p w (show 3*k+1≤3*l by omega)) (marked p w n l (by omega))
  have f := shifted p w (3*k) 0 _ a (before p w n l live ln).1
  rw [show 3*k%3=0 by omega] at f
  simpa [delay] using f

theorem agreement (n k l : Nat) (x : Word) (e : flow p w n=false::x)
    (kl : k<l) (ln : l<n) (d : Nat) (lo : 0<d) (hi : d<2*delay p w k) :
    Tint.output p w (cut p w n k+d)=Tint.output p w (cut p w n l+d) := by
  have live : flow p w n≠[] := by simp [e]
  have a := before p w n k live (by omega)
  have b := before p w n l live ln
  have f := marked p w n k (by omega)
  have g : delay p w k∣cut p w n l :=
    Nat.dvd_trans (divides p w (show 3*k≤3*l by omega)) (marked p w n l (by omega))
  rcases Nat.lt_trichotomy d (delay p w k) with u|u|u
  · exact shadow p w (3*k) _ _ d f g a.1 b.1 lo u
  · rw [u,a.2,Tint.low p w n x e,middle p w n k l live kl ln]
  have v : d=delay p w k+(d-delay p w k) := by omega
  rw [v,←Nat.add_assoc,←Nat.add_assoc]
  exact shadow p w (3*k) _ _ _ (Nat.dvd_add f (Nat.dvd_refl _))
    (Nat.dvd_add g (Nat.dvd_refl _)) (by omega) (by omega) (by omega) (by change d-delay p w k<delay p w k;omega)

theorem split (n k l : Nat) (live : flow p w n≠[]) (kl : k<l) (ln : l<n) :
    entry p w (cut p w n k+delay p w k) ∧ ¬entry p w (cut p w n l+delay p w k) := by
  have y := grows p w kl
  rw [inside p w n k _ live (by omega) (Nat.le_refl _),
    inside p w n l _ live ln (Nat.le_of_lt y)]
  exact ⟨rfl,Nat.ne_of_lt y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cut
