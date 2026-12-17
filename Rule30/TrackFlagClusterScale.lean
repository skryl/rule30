import Rule30.TrackFlagRecallResult

/-! A later schedule, parameterized by a fixed number of extra
binary logarithms. The first epoch of a group is a power of two.
The clock recovers the group and the slot by shifts and lengths. -/
namespace Rule30.TrackPairRead.Cluster
set_option Elab.async false
set_option maxHeartbeats 1800000

def logs : Nat → Nat → Nat
  | 0,t => t
  | m+1,t => logs m t.log2

def tower : Nat → Nat → Nat
  | 0,k => k
  | m+1,k => 2^tower m k

def group (e : Nat) := 2^e.log2

def stride (q k : Nat) := q*2^(48*k)
def digits (q k : Nat) := q*2^(64*k)
def start (q m k : Nat) := q*2^tower m (digits q k)
def rank (q m t : Nat) := (logs m (t/q).log2/q).log2/64

variable {q a b k e t : Nat}

theorem increasing (m : Nat) (d : a≤b) : logs m a≤logs m b := by
  induction m generalizing a b with
  | zero => exact d
  | succ m ih => exact ih (Short.ascending d)

theorem tall (m k : Nat) : k≤tower m k := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem raised (h : 0<k) : 2^k≤t ↔ k≤t.log2 := by
  by_cases l : t=0
  · rw [l,Nat.log2_zero]
    have := Nat.two_pow_pos k
    omega
  exact (Nat.le_log2 l).symm

theorem inverse (m : Nat) (l : 0<k) : tower m k≤t ↔ k≤logs m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [tower,logs,raised (Nat.lt_of_lt_of_le l (tall m k)),ih]

theorem scaled (v : 0<q) (h : 0<k) : q*2^k≤t ↔ k≤(t/q).log2 := by
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le v,raised h]

theorem reached (m : Nat) (v : 0<q) (h : 0<k) :
    start q m k≤t ↔ k≤rank q m t := by
  have b : 0<digits q k := Nat.mul_pos v (Nat.two_pow_pos _)
  rw [start,scaled v (Nat.lt_of_lt_of_le b (tall m _)),inverse m b,digits,
    scaled v (by omega),rank,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm k]

theorem range (v : 0<q) (l : 0<k) (m : Nat) (d : start q m k≤t) :
    digits q k≤logs (m+1) t := by
  have h : k≤rank q m t := (reached m v l).mp d
  have a : 64*k≤(logs m (t/q).log2/q).log2 := by unfold rank at h;omega
  exact Nat.le_trans ((scaled v (by omega : 0<64*k)).mpr a)
    (increasing m (Short.ascending (Nat.div_le_self t q)))

theorem groupPos (e : Nat) : 0<group e := Nat.two_pow_pos _
theorem below (e : Nat) : e<2*group e := by
  have h := Nat.lt_log2_self (n:=e)
  rwa [Nat.pow_succ'] at h

theorem floor (h : 0<e) : group e≤e := Nat.log2_self_le (Nat.ne_of_gt h)

theorem fixed (a b : Nat) (l : group a≤b) (u : b<2*group a) :
    group b=group a := by
  apply congrArg (fun n : Nat => 2^n)
  exact TrackFlag.Slate.level l (by rw [Nat.pow_succ'];exact u)

theorem head (e : Nat) : group (group e)=group e :=
  fixed _ _ (Nat.le_refl _) (by have := groupPos e;omega)

theorem double (e : Nat) : group (2*group e)=2*group e := by
  unfold group
  rw [←Nat.pow_succ',Nat.log2_two_pow]

end Rule30.TrackPairRead.Cluster
