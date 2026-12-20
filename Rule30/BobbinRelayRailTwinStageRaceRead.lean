import Rule30.BobbinRelayRailTwinStageRaceRun

/-!
The relative count is measured by the same moving sample grid for all
inputs. Each balanced group adds one relative pulse. Each following group
either consumes one pulse or adds three, depending on the retained marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

variable {x : Tape} {n i k j : Nat} {b : Bool}

theorem exactFront (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=stock k) (j : Nat) :
    Ahead x (n+2852*j) (i+count b k j) := AndWave.exactFront (run hn h d j).1

theorem enough (l : b=true ∨ j≤i+2*k) : 133*j≤i+count b k j := by
  cases b <;> simp [count] at * <;> omega

theorem probe (hn : 2≤n) (h : Primed x (n+1) pulse (15*i) (Turn.lead b))
    (d : drop x (n+1)=stock k) (p : 0<j) (l : b=true ∨ j≤i+2*k) :
    steps x (1995*j) (n+2852*j)=(b || decide (j<i+2*k)) := by
  have t := exactFront (by omega) h d j
  rw [show n+1+2852*j=n+2852*j+1 by omega] at t
  have e := forward_sample t (enough l)
  rw [run_eq,show 15*(133*j)=1995*j by omega] at e
  rw [e]
  cases b
  · rw [Bool.false_or]
    change (133*j != i+(134*min k j+132*(j-k)))=_
    have lim : j≤i+2*k := l.resolve_left (by decide)
    by_cases u : j<i+2*k
    · rw [decide_eq_true u];exact bne_iff_ne.mpr (by omega)
    rw [decide_eq_false u,show i+(134*min k j+132*(j-k))=133*j by omega,bne_self_eq_false]
  · rw [Bool.true_or];exact bne_iff_ne.mpr (by simp [count];omega)

theorem consume {r z : Nat} (l : 0<r)
    (h : Primed x n pulse (15*(z+r)) (Turn.lead b)) :
    Primed (steps x (15*r)) n pulse (15*z) (Turn.lead b) := by
  have e := AndWave.exactFront h
  have v := Renew.prefixTrain (r:=r) e (by omega)
  have t := e.1
  rw [Nat.mul_add,Nat.add_comm (15*z),steps_add,Nat.add_comm (15*r),Profile.join,append_train] at t
  have a := (List.append_inj t (by rw [size,train_len];rfl)).1
  have y : past pulse (15*z)=train pulse [] z := by
    unfold past part
    rw [show 15*z%15=0 by omega,show 15*z/15=z by omega];rfl
  have m := h.mark
  rw [Nat.mul_add,Nat.add_comm (15*z),steps_add] at m
  refine ⟨rfl,?_,a.trans y.symm,m⟩
  cases r with
  | zero => omega
  | succ r =>
    have p : At (steps x (15*(r+1))) n (pulse ++ train pulse [] r) := by
      rw [At,List.length_append,train_len,show pulse.length=15 by rfl,
        List.length_nil,show 15+(15*r+0)=15*(r+1) by omega]
      exact v
    exact (At.take (a:=pulse.take 4) (b:=pulse.drop 4) (At.take p).1).1

theorem residual (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=stock k) (p : 0<j) (l : b=true ∨ j≤i+2*k) :
    Primed (steps x (1995*j)) (n+2852*j) pulse
      (15*(i+count b k j-133*j)) (Turn.lead b) := by
  have q := (run hn h d j).1
  rw [show 1995*j=15*(133*j) by omega]
  apply consume (by omega)
  rw [Nat.sub_add_cancel (enough l)]
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
