import Rule30.CompassGrowthCounterLineOffset

/-!
A repeated finite operation schedule. Beyond a bound determined
by the register sum and the period alone, the entire sequence of
potential zero tests repeats. No condition on the exits is used.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line

abbrev Phase (k : Nat) := Fin (k+1)
abbrev Ops (k : Nat) := Phase k → Op

def slot (k i : Nat) : Phase k := ⟨i%(k+1),Nat.mod_lt _ (by omega)⟩
def next {k : Nat} (q : Phase k) := slot k (q.val+1)

theorem advance (k i : Nat) : next (slot k i)=slot k (i+1) := by
  apply Fin.ext
  exact Nat.mod_add_mod _ _ _

theorem wraps (k i : Nat) : slot k ((k+1)+i)=slot k i := by
  apply Fin.ext
  exact Nat.add_mod_left _ _

theorem skip (k n i : Nat) : slot k (n*(k+1)+i)=slot k i := by
  apply Fin.ext
  exact Nat.mul_add_mod_self_right _ _ _

variable {k : Nat} (p : Ops k) (m : Money)

def profile : Nat → Pairing
  | 0 => Pairing.beginAt
  | i+1 => (profile i).proceed (p (slot k i))

theorem debit (i : Nat) : (profile p i).x.debit≤i ∧ (profile p i).y.debit≤i := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ i ih =>
    rw [profile]
    cases p (slot k i) <;> simp [Pairing.proceed,Offset.inc,Offset.dec] <;> omega

def memory (i : Nat) := (profile p i).get m

theorem update (i : Nat) : memory p m (i+1)=(p (slot k i)).act (memory p m i) := by
  rw [memory,profile,Pairing.value];rfl

def flags (i : Nat) := (profile p i).flag m (p (slot k i))

theorem cycle (n i : Nat) :
    memory p m (n*(k+1)+i)=memory p (memory p m (n*(k+1))) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,update,skip,ih,update]

theorem fields (n : Nat) :
    let a := profile p (k+1)
    memory p m (n*(k+1))=⟨a.x.repeatAt m.x n,a.y.repeatAt m.y n⟩ := by
  induction n with
  | zero => simp [memory,profile,Pairing.beginAt,Pairing.get,Offset.get,Offset.repeatAt]
  | succ n ih =>
    rw [Nat.succ_mul,cycle,ih]
    rfl

def bound (k : Nat) (m : Money) := m.x+m.y+k+1
def limit (k : Nat) (m : Money) := (bound k m+1)*(k+1)

theorem periodic {n i : Nat} (h : bound k m≤n) (l : i<k+1) :
    flags p m ((n+1)*(k+1)+i)=flags p m (n*(k+1)+i) := by
  have a := debit p i
  have s (u : Offset) (x : Nat) (r : x<n) :
      u.repeatAt x n=u.repeatAt x (n+1) ∨
        (n≤u.repeatAt x n ∧ n+1≤u.repeatAt x (n+1)) := by
    by_cases d : u.debit<u.credit
    · exact .inr ⟨u.grows d _ _,u.grows d _ _⟩
    have := u.shrinks (by omega) x n
    omega
  have ex := s (profile p (k+1)).x m.x (by unfold bound at h;omega)
  have ey := s (profile p (k+1)).y m.y (by unfold bound at h;omega)
  rw [flags,flags,Pairing.test,Pairing.test,skip,skip]
  change (p (slot k i)).flag (memory p m ((n+1)*(k+1)+i))=
    (p (slot k i)).flag (memory p m (n*(k+1)+i))
  rw [cycle,cycle p m n i,fields,fields]
  unfold bound at h
  cases p (slot k i) <;> simp only [Op.flag,memory,Pairing.get,Offset.get] <;>
    apply decide_eq_decide.mpr <;> omega

theorem repeats (t : Nat) (l : limit k m≤t) :
    flags p m t=flags p m (t-(k+1)) ∧ slot k t=slot k (t-(k+1)) := by
  let d := k+1
  let n := t/d
  let i := t%d
  have b : bound k m+1≤n := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr l
  have r : i<k+1 := Nat.mod_lt t (by omega)
  have a : t=n*(k+1)+i := by
    unfold n i d
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have e : t-(k+1)=(n-1)*(k+1)+i := by
    have h : n-1+1=n := by omega
    have g : (n-1)*(k+1)+(k+1)=n*(k+1) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,h]
    omega
  have f := periodic p m (n:=n-1) (by omega) r
  rw [show n-1+1=n by omega] at f
  rw [e,a,skip,skip]
  exact ⟨f,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
