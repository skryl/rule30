import Rule30.WatchHeadCanalOctetAverage

/-! One common phase with at least a one-eighth fraction of high
decoys. The optimizing parameter is the length alone once a clock
and the shape of the two shifted probes are chosen. -/
namespace Rule30.Cable.Octet

def score (g : Nat → Nat → Nat) (n k : Nat) := total (g k) n
def choose (g : Nat → Nat → Nat) (n N : Nat) := peak (score g n) N

theorem dense (g : Nat → Nat → Nat) (n N : Nat) (l : 0<N)
    (h : ∀i<n,N≤8*total (fun k => g k i) N) :
    n≤8*score g n (choose g n N) := by
  have z (w : Nat → Nat) (m : Nat) : total (fun i => 8*w i) m=8*total w m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [total,ih,total,Nat.mul_add]
  have a := sum_le (fun _ => N) (fun i => 8*total (fun k => g k i) N) n (fun i u => h i u)
  rw [sum_const,z,←exchange] at a
  have b := sum_le (score g n) (fun _ => score g n (choose g n N)) N
    (fun i u => maximal (score g n) N i (Nat.le_of_lt u))
  rw [sum_const] at b
  have r : N*n≤N*(8*score g n (choose g n N)) := by
    rw [Nat.mul_comm N n,←Nat.mul_assoc N 8,Nat.mul_comm N 8,Nat.mul_assoc]
    exact Nat.le_trans a (Nat.mul_le_mul_left 8 b)
  exact Nat.le_of_mul_le_mul_left r l

structure Column where
  value : Nat → Bool
  half : Nat
  positive : 0<half
  opposite : ∀j,value (j+half)=(!value j)

namespace Column
variable (u : Column)

def interval := u.half+u.half

theorem period (j : Nat) : u.value (j+u.interval)=u.value j := by
  rw [interval,←Nat.add_assoc,u.opposite,u.opposite,Bool.not_not]

def matchAt (x d k : Nat) := common (u.value (k+x+8*d))
  (u.value (k+x+d)) (u.value (k+x))

theorem eligible (x d : Nat) :
    u.interval≤8*total (u.matchAt x d) u.interval := by
  apply average (u.matchAt x d) d
  · intro i
    unfold matchAt
    simp only [Nat.add_right_comm i u.interval x,Nat.add_right_comm (i+x) u.interval,u.period]
  intro k
  exact window (fun i => u.value (i+x+8*d)) (fun i => u.value (i+x+d))
    (fun i => u.value (i+x)) d
    (fun i => by dsimp only;congr 1;omega) (fun i => by dsimp only;congr 1;omega) k

theorem inverted (x d k : Nat) : u.matchAt x d (k+u.half)=u.matchAt x d k := by
  unfold matchAt
  simp only [Nat.add_right_comm k u.half x,Nat.add_right_comm (k+x) u.half,u.opposite]
  simp [common]

end Column
end Rule30.Cable.Octet
