import Rule30.TrackSignalResult

/-! Compare the low k body bits with any fixed target using k moving
taps. Both snapshots can be delayed by the same arbitrary number of
ticks in the moving frame. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Ruler (frame)
set_option Elab.async false

def taps (c : Clock) (j k : Nat) (x y : Row) :=
  (List.range k).all fun r => x (c.tap (j+r))==y (c.tap (j+r))

private theorem forward (c : Clock) (n d j k s : Nat) (l : 2^j ∣ d) :
    (∀r,r<k → frame (c.row (n+d)) s (c.tap (j+r))=frame (c.row n) s (c.tap (j+r))) ↔
      2^(j+k) ∣ d := by
  constructor
  · intro h
    by_cases z : d=0
    · rw [z];exact Nat.dvd_zero _
    let i := Gray.index (d-1)
    obtain ⟨m,e⟩ := Gray.boundary (d-1)
    have v : 2^i*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel (by omega)]
    have u : j≤i := by
      by_cases a : i<j
      · have t := Nat.dvd_trans (Nat.pow_dvd_pow 2 a) l
        rw [←v,Nat.pow_succ] at t
        have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) t
        omega
      omega
    by_cases p : i<j+k
    · have a : Rightmost (c.row (n+d)) (c.row n) (c.tap i) := by
        rw [←v]
        refine ⟨?_,c.periodic _ _ _⟩
        rw [c.stride,decide_eq_true (by omega),Bool.xor_true]
        simp
      have b := h (i-j) (by omega)
      rw [Nat.add_sub_of_le u] at b
      exact ((Ruler.front a s).1 b).elim
    rw [←v]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rintro ⟨m,rfl⟩ r b
  apply Ruler.same _ _ _ (Int.le_refl _)
  exact fun i h => c.periodic _ _ m i (Int.lt_of_lt_of_le (c.decreasing (by omega)) h)

theorem compare (c : Clock) (n m j k s : Nat) (g : n%2^j=m%2^j) :
    taps c j k (frame (c.row n) s) (frame (c.row m) s)=true ↔
      n%2^(j+k)=m%2^(j+k) := by
  simp only [taps,List.all_eq_true,List.mem_range,beq_iff_eq]
  have h (u v : Nat) (l : v≤u) (a : u%2^j=v%2^j) :
      (∀r,r<k → frame (c.row u) s (c.tap (j+r))=frame (c.row v) s (c.tap (j+r))) ↔
        u%2^(j+k)=v%2^(j+k) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [←c.residue,c.period] at a ⊢
    exact forward c _ _ _ _ _ a
  rcases Nat.le_total m n with l|l
  · exact h _ _ l g
  rw [eq_comm (a:=n%2^(j+k)),←h _ _ l g.symm]
  exact forall_congr' fun i => forall_congr' fun _ => eq_comm

private theorem shift_mod (a b d m : Nat) :
    (a+b)%m=(a+d)%m ↔ b%m=d%m := by
  constructor
  · intro e
    have u := Nat.mod_add_div (a+b) m
    have v := Nat.mod_add_div (a+d) m
    rw [e] at u
    have w : b+m*((a+d)/m)=d+m*((a+b)/m) := by omega
    rw [←Nat.add_mul_mod_self_left b m ((a+d)/m),w,Nat.add_mul_mod_self_left]
  intro e
  rw [←Nat.add_mod_mod,←Nat.add_mod_mod a d,e]

def reference (c : Clock) (j k target : Nat) :=
  c.offset (2^j*(2*target+5)) (j+1+k)

def test (c : Clock) (t j k target s : Nat) :=
  taps c (j+1) k (frame (c.row t) s) (frame (c.row (reference c j k target)) s)

theorem exact_test {c : Clock} {j t : Nat} {w : Word} (k target s : Nat)
    (a : c.E+t=age j w) : test c t j k target s=true ↔ body w%2^k=target%2^k := by
  have r (u : Nat) (l : u≤k) :
      t%2^(j+1+u)=reference c j k target%2^(j+1+u) ↔ body w%2^u=target%2^u := by
    rw [←shift_mod c.E,reference,c.offset_age,a,age]
    have e : 2^(j+1+u) ∣ 2^(j+1+k)*(c.E+1) :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
    rw [Nat.add_mod _ (2^(j+1+k)*(c.E+1)),Nat.mod_eq_zero_of_dvd e]
    simp only [Nat.add_zero,Nat.mod_mod]
    have d (z : Nat) : 2^j*(2*z+5)=2^j*5+2^(j+1)*z := by
      rw [Nat.mul_add,Nat.pow_succ,Nat.mul_assoc,Nat.add_comm]
    rw [d,d,shift_mod,Nat.pow_add 2 (j+1),Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact ⟨Nat.mul_left_cancel (Nat.two_pow_pos _),congrArg _⟩
  rw [test,compare _ _ _ _ _ _ ((r 0 (Nat.zero_le _)).mpr (by rw [Nat.pow_zero,Nat.mod_one,Nat.mod_one])),r _ (Nat.le_refl _)]

end Rule30.DoubleRelay.Bobbin.Track.Timing
