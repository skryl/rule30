import Rule30.WatchHeadGaugePair

/-! Only one instruction changes the controller in this family. An
arbitrarily long prefix of low results is followed by a sustained run
of high results. The same XOR opcodes are used at every position. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def hold : Job := ⟨6,false⟩
def toggle : Job := ⟨6,true⟩
def train (n : Nat) := List.replicate n hold
def serial (n m : Nat) := train n++toggle::train m
def word (n m : Nat) := List.replicate n false++true::List.replicate m false
def seed (n m : Nat) := (machine parity cold).row (word n m)

theorem encoded (n m : Nat) : parity (word n m)=serial n m := by
  simp [parity,word,serial,train,hold,toggle]

theorem assembled (n m : Nat) :
    Carries (seed n m) 0 0 false 1 (load (close (serial n m)) blank) := by
  have h := start parity cold (word n m)
  rwa [encoded] at h

theorem hold_act (q : Bool) : hold.act q=q := by cases q <;> decide +kernel

theorem toggle_act (q : Bool) : toggle.act q=(!q) := by cases q <;> decide +kernel

theorem train_cons (n : Nat) : train (n+1)=hold::train n := List.replicate_succ

theorem train_add (n m : Nat) : train (n+m)=train n++train m := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,train_cons,train_cons,ih,List.cons_append]

theorem trained (n : Nat) (q : Bool) (z : Int) :
    answer q (train n)=q ∧ elapsed q (train n)=cost q*n ∧
    balance z q (train n)=if q then z-↑n else z+↑n := by
  induction n generalizing z with
  | zero => simp [train,answer,elapsed,balance_nil]
  | succ n ih =>
    rw [train_cons,answer,elapsed,balance_cons,hold_act]
    have g := ih (update z q)
    rw [g.1,g.2.1,g.2.2,Nat.mul_succ]
    cases q <;> simp [update,cost] <;> omega

theorem trainValid (n : Nat) (q : Bool) (z : Int)
    (l : 0<z) (u : q=true → (n:Int)<z) : Valid (train n) z q := by
  induction n generalizing z with
  | zero => exact valid_nil l
  | succ n ih =>
    rw [train_cons]
    apply Valid.cons l
    rw [hold_act]
    apply ih
    · cases q <;> simp [update] at u ⊢ <;> omega
    intro g
    rw [g]
    have := u g
    simp [update]
    omega

theorem reserve (n m : Nat) (g : m<n) : Valid (serial n m) 1 false := by
  apply (trainValid n false 1 (by decide) (by simp)).append
  rw [(trained n false 1).1,(trained n false 1).2.2]
  apply Valid.cons (by simp;omega)
  rw [toggle_act]
  apply trainValid <;> simp [update] <;> omega

theorem serial_result (n m : Nat) :
    answer false (serial n m)=true ∧
    elapsed false (serial n m)=683*n+668*(m+1) ∧
    balance 1 false (serial n m)=(n:Int)-↑m := by
  have app (a b : Program) (q : Bool) : answer q (a++b)=answer (answer q a) b := by
    induction a generalizing q with
    | nil => rfl
    | cons u a ih => rw [List.cons_append,answer,answer,ih]
  rw [serial,app,elapsed_append,balance_append,
    (trained n false 1).1,(trained n false 1).2.1,(trained n false 1).2.2,
    answer,elapsed,balance_cons,toggle_act]
  simp only [Bool.not_false,update,Bool.false_eq_true,↓reduceIte]
  rw [(trained m true 0).1,(trained m true 0).2.1,(trained m true (_-1)).2.2]
  simp [cost]
  omega

theorem serial_prefix (n m : Nat) (h : n≤m) :
    ∃ a u b,serial n m=a++u::b ∧ Last a u 1 false ∧ elapsed false a=1351*n := by
  cases n with
  | zero =>
    exact ⟨[],toggle,train m,rfl,⟨valid_nil (by decide),rfl,by decide⟩,rfl⟩
  | succ n =>
    refine ⟨serial (n+1) n,hold,train (m-(n+1)),?_,?_,?_⟩
    · rw [serial,serial,List.append_assoc,List.cons_append,←train_cons,←train_add,
        show n+(m-(n+1)+1)=m by omega]
    · have z := serial_result (n+1) n
      refine ⟨reserve _ _ (by omega),by rw [z.2.2];omega,?_⟩
      rw [hold_act,z.1]
    rw [(serial_result _ _).2.1]
    omega

theorem switchTime (n m : Nat) (h : n≤m) :
    lamp (seed n m) (ticksAt n) ∧ ∀ v<ticksAt n,¬lamp (seed n m) v := by
  obtain ⟨a,u,b,e,r,c⟩ := serial_prefix n m h
  have g := first parity cold (word n m) a u b ((encoded n m).trans e) r
  dsimp only [cold] at g
  rw [c] at g
  exact g

theorem threshold (n m : Nat) : (∃ t,lamp (seed n m) t) ↔ n≤m := by
  refine ⟨fun a => Nat.le_of_not_gt (fun g => ?_),fun h => ⟨_,(switchTime n m h).1⟩⟩
  have e := (correct parity cold (word n m)).mp a
  rw [encoded] at e
  exact (reserve _ _ g).safe e

end Rule30.HeadGauge
