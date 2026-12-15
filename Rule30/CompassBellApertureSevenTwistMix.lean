import Rule30.CompassBellApertureSevenTwistFront

/-!
A sharper separation lemma. At the last step before a command
arrives there can be just one undisturbed cell between the two
patches. Rule 30 adds its left input by XOR independently of the
other two inputs. That makes a single common cell sufficient.
-/
namespace Rule30.Watched.Control.Seven.Edge.Twist
open Torch

variable {x y : Row} {d n : Nat} {l m : Int}

private theorem middle (a b c f g : Bool) :
    localRule f b g = (localRule a b g ^^ localRule a b c ^^ localRule f b c) := by
  decide +revert +kernel

theorem adjacent (u : ∀ i : Int,i≤m+1 → x i=wall d i) (v : Outside y d l m) :
    step (mix d x y)=mix (d+1) (step x) (step y) := by
  funext i
  by_cases w : i≤m
  · have e : step x i=wall (d+1) i := by
      rw [step,u _ (by omega),u _ (by omega),u _ (by omega),behind]
    rw [Torch.patch e,step,step,Torch.patch (u _ (by omega)),Torch.patch (u _ (by omega)),Torch.patch (u _ (by omega))]
  by_cases q : m+1<i
  · have e : step y i=wall (d+1) i := by
      rw [step,v.upper _ (by omega),v.upper _ (by omega),v.upper _ (by omega),behind]
    rw [Torch.base e,step,step,Torch.base (v.upper _ (by omega)),Torch.base (v.upper _ (by omega)),
      Torch.base (v.upper _ (by omega))]
  rw [step,Torch.patch (u _ (by omega)),Torch.base (v.upper _ (by omega)),Torch.base (v.upper _ (by omega)),
    mix,step,step,←behind,u (i-1) (by omega),u i (by omega),v.upper i (by omega),
    v.upper (i+1) (by omega)]
  exact middle _ _ _ _ _

def Lane (x : Row) (n : Nat) (m : Int) := ∀ d<n,∀ i : Int,i≤m → run x d i=wall d i

theorem overlay (u : Lane x n m) (v : Outside y n l m) (w : d≤n) :
    run (mix 0 x (pull n m y)) d=mix d (run x d) (run (pull n m y) d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),run,run]
    exact adjacent (m:=m-(↑n-↑d)) (fun i h => u d (by omega) i (by omega))
      (v.back.2 d (by omega))

theorem arrival (u : Lane x n m) (v : Outside y n l m) (p : n%7=0) :
    run (mix 0 x (pull n m y)) n=mix 0 (run x n) y := by
  rw [overlay u v (Nat.le_refl _),v.back.1]
  funext i
  rw [mix,mix,wall,wall,p]

theorem avoid (u : Lane x n m) (v : Outside y n l m) (a : 1≤l-18*↑n) (b : 1≤m) :
    ∀ d<n,¬alarm.fires (run (mix 0 x (pull n m y)) d) := by
  intro d h
  have w (i : Int) (e : i≤1) : run (mix 0 x (pull n m y)) d i=wall d i := by
    rw [overlay u v (Nat.le_of_lt h),Torch.base ((v.back.2 _ (Nat.le_of_lt h)).lower _ (by omega)),
      u _ h _ (by omega)]
  have f : ¬alarm.fires (wall d) := fun t => silent ⟨d,by rw [ether];exact t⟩
  rw [Watched.alarm_iff] at f ⊢
  rw [w _ (by omega),w _ (by omega)]
  exact f

end Rule30.Watched.Control.Seven.Edge.Twist
