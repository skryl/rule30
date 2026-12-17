import Rule30.TrackFlagRegistersBuffer

/-! Explicit mixed-radix packing. The complete raw packet checker
fits in 83 bits for the first universal table and 72 for the twin,
excluding the fixed read-only appendant table and the front sensor. -/
namespace Rule30.TrackFlag.Slate.Registers
open TrackPairRead.Wide (longest)
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 2000000

def pair (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨i.val*n+j.val,by
    have d := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at d
    omega⟩

def flag (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩

theorem split {i k : Fin m} {j l : Fin n} (h : pair i j=pair k l) :
    i=k ∧ j=l := by
  have v : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have d : j.val+n*i.val=l.val+n*k.val := by
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_comm l.val,Nat.mul_comm n]
    exact congrArg Fin.val h
  have a := congrArg (·/n) d
  have b := congrArg (·%n) d
  dsimp only at a b
  rw [Nat.add_mul_div_left _ _ v,Nat.add_mul_div_left _ _ v,
    Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt l.isLt] at a
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt l.isLt] at b
  exact ⟨Fin.ext (by omega),Fin.ext b⟩

theorem bit {a b : Bool} (h : flag a=flag b) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

def count (p : CTS.Program) := p.size*p.size*(longest p+1)*2*16*65536

def key (b : Buffer p) : Fin (count p) :=
  pair (pair (pair (pair (pair b.core.phase b.core.source) b.core.offset)
    (flag b.core.ok)) b.index) b.value

theorem unique {a b : Buffer p} (h : key a=key b) : a=b := by
  rcases a with ⟨⟨i,j,k,z⟩,m,u⟩
  rcases b with ⟨⟨r,s,t,d⟩,x,y⟩
  simp only [key] at h
  obtain ⟨a1,vy⟩ := split h
  obtain ⟨a2,vx⟩ := split a1
  obtain ⟨a3,g⟩ := split a2
  obtain ⟨a4,vt⟩ := split a3
  obtain ⟨vr,vs⟩ := split a4
  rw [bit g,vy,vx,vt,vr,vs]

theorem total (p : CTS.Program) : longest p≤((List.ofFn p.rules).map List.length).sum := by
  unfold longest
  generalize (List.ofFn p.rules).map List.length=x
  induction x with
  | nil => exact Nat.zero_le _
  | cons y l ih => rw [List.foldr_cons,List.sum_cons];exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem eight : count Fixed.source≤2^83 := by
  have h := Nat.le_trans (total Fixed.source) Fixed.size_bound
  rw [count,Fixed.eight]
  omega

theorem twin : count Twin.Fixed.program≤2^72 := by
  have h := Nat.le_trans (total Twin.Fixed.program) Twin.Fixed.size_bound
  rw [count,show Twin.Fixed.program.size=8 from rfl]
  omega

end Rule30.TrackFlag.Slate.Registers
