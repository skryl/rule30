import Rule30.TrackPairReadShortResult

/-! Bit widths for the original arithmetic path. The widest part of
the calculation is the packed array of output positions with the
fixed phase masks. Its workspace fits in the ordinary clock. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Queue (panel signals body)
open Pulse (Word)
open Serial (scale epoch)
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem signalWidth (w : Word) : w.length≤(signals w).log2+1 := by
  have a : 2^w.length≤body w+1 := by
    induction w with
    | nil => decide
    | cons b w ih =>
      rw [List.length_cons,Nat.pow_succ,body]
      omega
  cases w with
  | nil => simp
  | cons b w =>
    rw [List.length_cons,Nat.pow_succ] at a
    have x := Queue.twice (b::w)
    change 2*signals (b::w)=_ at x
    have h : 2^w.length≤signals (b::w) := by omega
    have n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
    exact Nat.succ_le_succ ((Nat.le_log2 n).mpr h)

theorem maxLimit (l : List Nat) (d : Nat) (u : ∀x∈l,x≤d) :
    l.foldr Nat.max 0≤d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h := ih fun x m => u x (List.mem_cons_of_mem a m)
    exact Nat.max_le.mpr ⟨u a List.mem_cons_self,h⟩

theorem widthBound (p : CTS.Program) : longest p≤Queue.width p := by
  apply maxLimit
  intro x h
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact Nat.le_trans (signalWidth _) (Queue.enough p i)

theorem periodBound (p : CTS.Program) :
    16*(Queue.width p*p.size)≤(panel p).P := by
  rw [←Queue.length]
  let d := (Queue.data p).length
  have a : d≤2^(d-1) := by have : d-1<2^(d-1) := Nat.lt_two_pow_self;omega
  change 16*d≤2*2^(d+2-3)*2^4
  rw [show d+2-3=d-1 by omega]
  omega

/-- A generous budget in bits for all products and shifts in the packer. -/
def budget (p : CTS.Program) (n : Nat) := 4*pitch p n*(n+1)*(p.size+1)

theorem pitchBound (p : CTS.Program) (n : Nat) :
    pitch p n≤12*Queue.width p*2^(2*n) := by
  have a : n+1≤2^n := Nat.lt_two_pow_self
  have b : longest p+2≤3*Queue.width p := by
    have := widthBound p
    unfold Queue.width at *
    omega
  have l : guard p n+1≤4*(n+1)*(longest p+2) := by
    rw [show longest p+2=longest p+1+1 from rfl,Nat.mul_add _ _ 1,Nat.mul_one,guard]
    omega
  have g := Nat.le_trans l (Nat.mul_le_mul (Nat.mul_le_mul_left 4 a) b)
  apply Nat.le_trans (Nat.mul_le_mul g (Nat.le_of_succ_le a))
  rw [show 2*n=n+n by omega,Nat.pow_add,show 12=4*3 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem quota (p : CTS.Program) (n : Nat) : budget p n≤scale (panel p)*2^(4*n) := by
  have a : n+1≤2^n := Nat.lt_two_pow_self
  have b : p.size+1≤2*p.size := by have := p.positive;omega
  have q : 96*(Queue.width p*p.size)≤scale (panel p) := by
    have := periodBound p
    unfold scale
    omega
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 (pitchBound p n)) a) b)
  apply Nat.le_trans _ (Nat.mul_le_mul q (Nat.pow_le_pow_right (by decide) (by omega : 3*n≤4*n)))
  rw [show 3*n=2*n+n by omega,Nat.pow_add,show 96=4*12*2 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem workspace (p : CTS.Program) (e n : Nat)
    (h : n≤(e/scale (panel p)).log2/4) : budget p n≤e := by
  by_cases a : n=0
  · simp [a,budget,pitch]
  have l : 4*n≤(e/scale (panel p)).log2 := by omega
  have z : e/scale (panel p)≠0 := by
    intro v
    rw [v,Nat.log2_zero] at l
    omega
  have u := Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.log2_self_le z)
  have b := Nat.mul_le_mul_left (scale (panel p)) u
  rw [Nat.mul_comm _ (e/_)] at b
  exact Nat.le_trans (quota p n) (Nat.le_trans b (Nat.div_mul_le_self ..))

theorem atTime (p : CTS.Program) (u k : Nat) :
    let n := (epoch u/scale (panel p)).log2/4-k
    2*budget p n≤u.log2 := by
  have a := workspace p (epoch u) _ (Nat.sub_le ((epoch u/scale (panel p)).log2/4) k)
  have b := Short.ascending (Nat.div_le_self u 3)
  dsimp only
  unfold epoch at *
  omega

theorem atOrdinaryTime (p : CTS.Program) (t k : Nat) :
    let u := t/(panel p).P
    let n := (epoch u/scale (panel p)).log2/4-k
    2*budget p n≤t.log2 :=
  Nat.le_trans (atTime p _ k) (Short.ascending (Nat.div_le_self t _))

end Rule30.TrackPairRead.Wide
