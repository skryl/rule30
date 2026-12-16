import Rule30.QueueDialReachTaps

/-! Exact rank for an ordinary-tick first report after the input has
been consumed. Its position depends on the generated word, including
one extra rank for some maximal words such as the empty tape. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
open Compass.Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age)

def rank (w v : Word) (k : Nat) :=
  k+v.length+1+(if Binary.body v+2=2^(v.length+1) ∧ age 0 w≤2^k then 1 else 0)

variable (w v : Word) (k : Nat)

theorem initial : age 0 w≤2^(w.length+2)+1 := by
  have h := (Binary.bounds w).2
  rw [age,Nat.pow_zero,Nat.one_mul,show w.length+2=w.length+1+1 from rfl,Nat.pow_succ]
  omega

theorem window (h : w.length<k) :
    2^rank w v k≤age k v-age 0 w ∧ age k v-age 0 w<2^(rank w v k+1) := by
  have a : age 0 w≤2^k*2+1 := by
    have m := Nat.pow_le_pow_right (by decide : 0<2) (show w.length+2≤k+1 by omega)
    rw [Nat.pow_succ _ k] at m
    have := initial w
    omega
  have p := Nat.two_pow_pos k
  have lo : 2^(k+v.length+1)+2^k*3≤age k v := by
    have z := (Binary.bounds v).1
    rw [age,Nat.add_assoc,Nat.pow_add,←Nat.mul_add,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have a2 : 2^(k+v.length+1+1)=2^(k+v.length+1)*2 := Nat.pow_succ ..
  by_cases m : Binary.body v+2=2^(v.length+1)
  · have y : age k v=2^(k+v.length+1+1)+2^k := by
      rw [age,show k+v.length+1+1=k+(v.length+1+1) by omega,
        Nat.pow_add,Nat.pow_succ _ (v.length+1),←m,←Nat.mul_succ]
      congr 1
      omega
    have bound : 2^k≤2^(k+v.length+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [rank]
    split
    · rw [Nat.pow_succ _ (k+v.length+1+1)]
      omega
    rw [Nat.add_zero]
    omega
  have z : age k v<2^(k+v.length+1+1) := by
    have r := (Binary.bounds v).2
    rw [age,show k+v.length+1+1=k+(v.length+1+1) by omega,Nat.pow_add,Nat.pow_succ _ (v.length+1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) p
  rw [rank,if_neg (fun l => m l.1),Nat.add_zero]
  omega

theorem empty (h : w.length+3≤k) : rank w [] k=k+2 := by
  have p := initial w
  have z : 2^(w.length+2+1)≤2^k := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ _ (w.length+2)] at z
  have := Nat.two_pow_pos (w.length+2)
  rw [rank,if_pos ⟨rfl,by omega⟩]
  rfl

theorem singleton : rank w [false] k=k+2 := by
  rw [rank,if_neg (fun g => (by decide : Binary.body [false]+2≠2^([false].length+1)) g.1)]
  rfl

theorem pair (b : Bool) : rank w [b,false] k=k+3 := by
  rw [rank,if_neg (fun g => (by cases b <;> decide : Binary.body [b,false]+2≠2^([b,false].length+1)) g.1)]
  rfl

def instant (c : Clock) (w v : Word) (k : Nat) := c.P*(age k v-age 0 w)

variable (c : Clock)

theorem range (h : w.length<k) :
    slot c (rank w v k)≤instant c w v k ∧
    instant c w v k<slot c (rank w v k+1) :=
  ⟨Nat.mul_le_mul_left _ (window w v k h).1,Nat.mul_lt_mul_of_pos_left (window w v k h).2 c.positive⟩

theorem required (h : w.length<k) {F : Movie → Prop}
    (f : first c F (instant c w v k)) :
    ¬above (c.tap (rank w v k)) F := needed c _ (range w v k c h).1 f

theorem sufficient (h : w.length<k) (g : c.P=1) :
    first c (pins c (rank w v k) (instant c w v k)) (instant c w v k) :=
  sparse c g _ _ (range w v k c h).2

theorem fixed (h : w.length<k) {m : Nat} (l : m≤k+v.length+1)
    {F : Movie → Prop} (f : first c F (instant c w v k)) :
    ¬above (c.d-↑m-1) F := by
  have z : m≤rank w v k := by unfold rank;omega
  exact depth c m (Nat.le_trans (Nat.mul_le_mul_left c.P
    (Nat.pow_le_pow_right (by decide) z)) (range w v k c h).1) f

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
