import Rule30.PentaPostPulse

/-! Time shifts of one board give many different continuation
functions on a single ray. All the test rows retain a zero east
half-line and finite support. -/
namespace Rule30.Penta.Post
set_option Elab.async false
open TrackOrigin (board)
open Rotor.Front.Pair.Compass.Gray (boundary index)
variable (c : CTS.Program) (w : List Bool)

def orbit (i : Nat) : Row :=
  fun z => (board c w).stream i (z+↑(endAt c w))

def depth (r : Nat) := ((endAt c w:Int) - (board c w).tap r).toNat
def stream (r i : Nat) := (board c w).stream i ((board c w).tap r)

theorem depth_eq (r : Nat) : (depth c w r:Int) = ↑(endAt c w)-(board c w).tap r := by
  have a := (Pulse.tap_bounds c w r).2
  rw [depth,Int.toNat_of_nonneg (by omega)]

theorem orbit_clear (i : Nat) : Clear (orbit c w i) := by
  intro z h
  rw [orbit,(board c w).fromSeed,Ruler.frame]
  exact TrackOrigin.endsAt (TrackOrigin.tail c w) _ _ (by unfold endAt; omega)

theorem orbit_bounded (i : Nat) : Bounded (orbit c w i) := by
  let q := board c w
  let t := q.P*i+1
  have k : q.e.site = 0 := rfl
  refine ⟨2*t+endAt c w+1,?_⟩
  intro n l
  rw [orbit,(board c w).fromSeed,Ruler.frame]
  apply (q.e.start.after t).2
  unfold t q at *
  omega

theorem orbit_ray (r i t : Nat) :
    ray (orbit c w i) (depth c w r) ((board c w).P*t) = stream c w r (i+t) := by
  rw [ray,depth_eq,stream,←(board c w).offset,Ruler.frame]
  unfold orbit
  rw [TrackOrigin.shifted]
  change run ((board c w).stream i) ((board c w).P*t)
    (↑((board c w).P*t) - (↑(endAt c w)-(board c w).tap r) + ↑(endAt c w)) = _
  congr 1
  omega

theorem odd_multiple {k r : Nat} (pos : 0<k) (b : k≤2^r) :
    ∃ n m, n*k=2^r*(2*m+1) := by
  obtain ⟨m,g⟩ := boundary (k-1)
  rw [Nat.sub_add_cancel pos] at g
  let h := Rotor.Front.Pair.Compass.Gray.index (k-1)
  have v : k=2^h*(2*m+1) := g
  have l : h≤r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [v] at b
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) b
  refine ⟨2^(r-h),m,?_⟩
  rw [v]
  rw [←Nat.mul_assoc,Nat.pow_sub_mul_pow 2 l]

theorem phases {r i j : Nat} (l : i<j) (u : j-i≤2^r) :
    ¬∀t,stream c w r (i+t)=stream c w r (j+t) := by
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have f (n : Nat) : stream c w r (i+n*k)=stream c w r i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,show i+(n*k+k)=i+k+n*k by omega,←h,ih]
  obtain ⟨n,m,g⟩ := odd_multiple (k:=k) (r:=r) (by omega) (by omega)
  specialize f n
  rw [g,stream,stream,(board c w).stride,decide_eq_true (by omega : (2*m+1)%2=1)] at f
  simp at f

end Rule30.Penta.Post
