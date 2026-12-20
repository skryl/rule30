import Rule30.BobbinRelayRailRecountCausal

/-!
A repeated counter loop with no runtime intervention. Each round
adds m to the bit returned by the previous round, spends exactly m,
and feeds the resulting positivity flag to NOR with a low operand.
The flag therefore alternates forever. Each m gives one periodic
program. Its intermediate counts are bounded by m+1.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle
open RingScan
set_option Elab.async false

def period (m : Nat) := 2*m+1
def start (m k : Nat) := period m*k
def gate (m k : Nat) := start m k+2*m
def script (m : Nat) : Script := fun i =>
  let r := i%period m
  if r<m then .load true else if r<2*m then .debit else .feedback false

def bit : Nat → Bool
  | 0 => false
  | k+1 => !(bit k)

theorem next (m k : Nat) : start m (k+1)=gate m k+1 := by
  rw [start,gate,start,Nat.mul_succ,period];omega

theorem phase (m k r : Nat) (l : r<period m) :
    script m (start m k+r)=
      if r<m then .load true else if r<2*m then .debit else .feedback false := by
  simp only [script,start,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt l]

theorem last (m k : Nat) : script m (gate m k)=.feedback false := by
  rw [gate,phase _ _ _ (by unfold period;omega),
    if_neg (by omega),if_neg (by omega)]

theorem climb (m k r : Nat) (l : r≤m) :
    value (script m) (start m k+r)=value (script m) (start m k)+r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [←Nat.add_assoc,value,phase _ _ _ (by unfold period;omega),
      if_pos (by omega : r<m),Op.execute,select,if_pos rfl,ih (by omega),Nat.add_assoc]

theorem spend (m k r : Nat) (l : r≤m) :
    value (script m) (start m k+(m+r))=value (script m) (start m k)+(m-r) := by
  induction r with
  | zero => exact climb m k m (by omega)
  | succ r ih =>
    rw [←Nat.add_assoc m r 1,←Nat.add_assoc,value,
      phase _ _ _ (by unfold period;omega),if_neg (by omega : ¬m+r<m),
      if_pos (by omega : m+r<2*m),Op.execute,ih (by omega)]
    omega

theorem returned (m k : Nat) :
    value (script m) (gate m k)=value (script m) (start m k) := by
  have e := spend m k m (by omega)
  rwa [Nat.sub_self,Nat.add_zero,show m+m=2*m by omega] at e

theorem alternates (m k : Nat) : value (script m) (start m k)=(bit k).toNat := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next,value,returned,ih,last,Op.execute,nor,bit]
    cases bit k <;> rfl

theorem all (m j : Nat) : valid (script m) j := by
  intro i _ e
  let r := i%period m
  let k := i/period m
  have a : i=start m k+r := by
    rw [start,Nat.add_comm];exact (Nat.mod_add_div _ _).symm
  have l : r<period m := Nat.mod_lt _ (by unfold period;omega)
  rw [a,phase _ _ _ l] at e
  split at e
  · contradiction
  split at e
  · rw [a,show r=m+(r-m) by omega,spend _ _ _ (by omega)]
    omega
  contradiction

theorem periodic (m : Nat) : Rec.Ultimately (seed (script m)) := by
  apply exterior (j:=0) (k:=period m) (by unfold period;omega)
  intro i
  simp [script]

theorem raw (m k : Nat) :
    run (row (seed (script m))) (time (script m) (gate m k) 0)
      (wire (script m) (gate m k) 4)=bit k := by
  rw [(input (all _ _) (last m k)).1,returned,alternates]
  cases bit k <;> rfl

theorem peak (m k : Nat) :
    value (script m) (start m k+m)=(bit k).toNat+m := by
  rw [climb _ _ _ (by omega),alternates]

theorem forced (m k : Nat) (v : Bool) :
    run (trial (script m) (gate m k) false v)
      (time (script m) (start m (k+1)) 0-time (script m) (gate m k) 0)
      (site (script m) (start m (k+1)) 0)=v := by
  rw [next,force (all _ _) (last m k)]
  cases v <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Recount.Cycle
