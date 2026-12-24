import Rule30.BobbinRelayRailTwinStageTurnGatedBundleAction

/-!
Two fixed terminal offsets read the entire retained rear independently
of the modified front. Inverse scans have an equivalent schedule of
ordinary single-cell observations at exponential dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def distance (r : Nat) := if r=0 then 208 else 259
def backwards (B r : Nat) := 15*(B+53+r)+distance r+1
def dateAt (d r : Nat) := 2^(d+15*r)-(if r=0 then 181 else 232+15*r)

variable {x s : Tape} {n j i k d r B : Nat} {a : Bool} {f : Program}

theorem splitTrain {u : Trace} {x : Tape} {n k d : Nat}
    (h : At x n (train pulse u (k+d))) : At (passes x (15*k)) n (train pulse u d) := by
  have e (k : Nat) : train pulse u (k+d)=train pulse [] k ++ train pulse u d := by
    induction k with
    | zero => simp [train]
    | succ k ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  rw [e] at h
  have v := (At.take h).2
  rw [train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at v
  exact v

theorem peek {t : Trace} {q : Carry} (h : At x (n+1) t)
    (e : t=t.take k++q::t.drop (k+1)) :
    passes x (t.take k).length.succ n=q.bit := by
  rw [e] at h
  have z := (At.take (a:=t.take k) (b:=q::t.drop (k+1)) h).2
  exact congrArg Carry.bit (show state (passes x (t.take k).length) (n+1)=q from
    (List.cons.inj z).1)

theorem measured (h : At x (n+1) (train pulse (terminal (j != 0))
    (j+reserve (j != 0)+(53+B)))) (l : r≤j) :
    passes x (backwards B r) n=(r==j) := by
  cases r with
  | zero =>
    rw [show backwards B 0=15*(B+53+13)+14 by simp [backwards,distance] <;> omega,passes_add]
    cases j with
    | zero =>
      rw [show 0+reserve (0 != 0)+(53+B)=B+53+13+0 by unfold reserve;simp <;> omega] at h
      exact peek (k:=13) (q:=hot) (splitTrain h) rfl
    | succ j =>
      rw [show j+1+reserve (j+1 != 0)+(53+B)=B+53+13+(j+4+1) by
        simp [reserve] <;> omega] at h
      have t := (At.take (a:=pulse) (b:=train pulse (terminal (j+1 != 0)) (j+4))
        (splitTrain h)).1
      exact peek (k:=13) (q:=warm) t rfl
  | succ r =>
    rw [show backwards B (r+1)=15*(B+53+(r+1)+17)+5 by simp [backwards,distance] <;> omega,
      passes_add]
    have jpos : j≠0 := by omega
    rw [bne_iff_ne.mpr jpos,show j+reserve true+(53+B)=B+53+(r+1)+17+(j-(r+1)) by
      simp [reserve] <;> omega] at h
    have t := splitTrain h
    by_cases e : r+1=j
    · rw [e,Nat.sub_self] at t
      rw [e,beq_self_eq_true]
      exact peek (k:=4) (q:=hot) t rfl
    rw [show j-(r+1)=j-(r+2)+1 by omega] at t
    have y := (At.take (a:=pulse) (b:=train pulse (terminal true) (j-(r+2))) t).1
    rw [show (r+1==j)=false by simp [e]]
    exact peek (k:=4) (q:=warm) y rfl

theorem dateEq (u : 1055+15*B≤d) (r : Nat) :
    dateAt d r=time B+date (d+15*r) (backwards B r) := by
  have y := Nat.lt_two_pow_self (n:=d+15*r)
  unfold dateAt time date backwards distance
  split <;> omega

namespace Input

theorem inverse (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) (l : Rear.cost j≤i) (u : r≤j) :
    passes (steps x (time B)) (backwards B r) (n+1119)=(r==j) :=
  measured (p.pending l).1.backward u

theorem rearRead (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) (l : Rear.cost j≤i)
    (u : r≤j) (v : n+1120≤d) (w : 1055+15*B≤d) :
    rayBit (Double.config x n) (dateAt d r)=(r==j) := by
  have y : backwards B r≤d+15*r := by unfold backwards distance;split <;> omega
  rw [sampleAt,dateEq w,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact p.inverse l u

theorem frontRead (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) (l : Rear.cost j≤i)
    (u : r≤i-Rear.cost j) :
    rayBit (Double.config x n) (time B+15*r)=(r != i-Rear.cost j) := by
  have e := (p.pending l).1.forward
  have z : Primed (steps x (time B)) (n+1120) pulse (15*(0+(i-Rear.cost j)))
      (lead (j != 0)) := by rw [Nat.zero_add];exact e
  have h := (sample (a:=Rear.value (i-Rear.cost j) j) (j:=0) (by omega) z).1 r u
  change steps (steps x (time B)) (0+15*r) (n+1120-1)=_ at h
  rw [Nat.zero_add,show n+1120-1=n+1119 by omega,←steps_add] at h
  rw [sampleAt]
  exact h

end Input

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
