import Rule30.BobbinRelayRailTwinStageFiveBreakPlan

/-!
One arbitrary current bit selects the two possible oscillator runs.
A trial may change only that bit. The number of hidden rounds is
fixed by the stock. No later branch decision is encoded in it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def supply (m : Nat) := start (plan (4*m))
def elapsed (j : Nat) := 2+23*j
def offset (j : Nat) := 6+35*j
def visible (m j : Nat) (b : Bool) := (j%2==0) || (b && decide (4*m<j))

variable {x : Tape} {n m : Nat}

theorem loop (hn : 2≤n) (h : drop x (n+1)=supply m) (j : Nat) :
    let z := steps x (elapsed j)
    Holds z (n+3+35*j) (value (x n) m j) ∧
    drop z (n+3+35*j+4)=plan (4*m-j) := by
  induction j with
  | zero => exact boot hn h
  | succ j ih =>
    obtain ⟨a,d⟩ := ih
    dsimp only
    rw [value,show elapsed (j+1)=elapsed j+23 by unfold elapsed;omega,
      show n+3+35*(j+1)=n+3+35*j+35 by omega,steps_add]
    by_cases l : j<4*m
    · rw [if_pos l]
      have v : value (x n) m j≠1 := by
        rw [before _ _ _ (by omega)]
        exact (warm_ok _ _).1
      rw [show 4*m-j=4*m-(j+1)+1 by omega,plan] at d
      exact waitStep (by omega) a v d
    rw [if_neg l,show 4*m-(j+1)=0 by omega]
    rw [show 4*m-j=0 by omega,plan] at d
    exact response (by omega) a (d.trans expose)

theorem live (hn : 2≤n) (h : drop x (n+1)=supply m) (j : Nat) :
    steps x (elapsed j) (n+offset j)=visible m j (x n) := by
  have z := stateBit (loop hn h j).1
  rw [phase_ok,show n+3+35*j+3=n+offset j by unfold offset;omega] at z
  exact z

theorem replaceLive (hn : 2≤n) (h : drop x (n+1)=supply m) (v : Bool) (j : Nat) :
    steps (replace x n v) (elapsed j) (n+offset j)=visible m j v := by
  have d : drop (replace x n v) (n+1)=supply m := by
    funext i
    rw [drop,replace,if_neg (by omega)]
    exact congrFun h i
  rw [live hn d,replace,if_pos rfl]

theorem recurring (hn : 2≤n) (h : drop x (n+1)=supply m) (j : Nat) :
    drop (steps x (elapsed (4*m+j))) (n+3+35*(4*m+j)+4)=stock := by
  have d := (loop hn h (4*m+j)).2
  rw [show 4*m-(4*m+j)=0 by omega] at d
  exact d

theorem periodic (hn : 2≤n) (h : drop x (n+1)=supply m) :
    ∃b p,0<p ∧ b+p≤2^(n+3+35*(4*m)+4+35+2*elapsed (4*m+1)) ∧ Repeats x b p := by
  have a := recurring hn h 1
  have b := recurring hn h 0
  rw [show n+3+35*(4*m+1)+4=n+3+35*(4*m)+4+35 by omega] at a
  exact Renew.periodic (by unfold elapsed;omega) (by decide) (a.trans b.symm)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
