import Rule30.CopperGuardSharpAlias

/-! For a genuine later low, establish position and phase one
round earlier. Only the final bit needs to arrive at the station. -/
namespace Rule30.Copper.GuardSharp
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (mask hold rearm)
open Center.Reverse (word short)
open Center (word_bit)
open GuardStamp (Until)

variable {x : Row} {r z : Tape} {t d n : Nat} {i s a b : Int}

def lock (r : Tape) (n d : Nat) := ∀j : Fin (n+5), d≤j.val+1 →
    read r j.val 0=expected (↑d-↑j.val)

instance (r : Tape) (n d : Nat) : Decidable (lock r n d) := by unfold lock;infer_instance

def confirm (n : Nat) (r : Tape) :=
  decide (¬∀d : Fin (n+1), ¬(3≤d.val ∧ lock r n d.val ∧ read r (d.val-3) 11=false))

theorem locked (w : 3≤d) :
    lock (record x i t) n d ↔ Pin (run x t) (i-↑n) (i-↑d) := by
  constructor
  · intro p j w y
    have u := p ⟨(i-j).toNat,by omega⟩ (by dsimp;omega)
    dsimp only at u
    rw [value,Nat.add_zero,show i-↑(i-j).toNat=j by omega,
      show (↑d:Int)-↑(i-j).toNat=j-(i-↑d) by omega] at u
    exact u
  intro p j y
  rw [value,Nat.add_zero,p _ (by omega) (by omega)]
  congr 1;omega

theorem raw (p : 3≤d) :
    read (record x i t) (d-3) 11=run x (t+11) (i-↑d+3) := by
  rw [value,show i-↑(d-3:Nat)=i-↑d+3 by omega]

theorem stable (e : ∀k≤n+3,r k=z k) : lock r n d ↔ lock z n d := by
  unfold lock
  apply forall_congr'
  intro j
  rw [uses e (j:=j.val) (u:=0) (by omega) (by omega)]

theorem finite (w : 4≤n) (e : ∀k≤n+7,r k=z k) : confirm n r=confirm n z := by
  have g (d : Fin (n+1)) : read r (d.val-3) 11=read z (d.val-3) 11 :=
    uses e (by omega) (by omega)
  have u (d : Nat) : lock r n d ↔ lock z n d := stable (fun k h => e k (by omega))
  simp only [confirm,g,u]

theorem located (h : Gate x a) : Pin x s a := by
  intro j _ e
  by_cases u : j<a
  · rw [expected,if_pos (by omega),h.1 _ u]
  have p := word_bit x a (show (j-a).toNat<4 by omega)
  rw [show a+↑(j-a).toNat=j by omega] at p
  rw [←p,expected,if_neg (by omega)]
  rcases (show (j-a).toNat=0 ∨ (j-a).toNat=1 by omega) with r|r <;>
    rcases h.2 with v|v|v <;> rw [v,r] <;> decide

end Rule30.Copper.GuardSharp
