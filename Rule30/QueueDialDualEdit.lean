import Rule30.QueueDialDualSelect

/-! A one-cell counterfactual at the first candidate date. The
copy is used to establish causality, not by the ordinary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
open Vote (Bits)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop_bit)

def earlyRow (v : Bits) := frame (Solo.row v) (Solo.date v)
def flip (x : Row) : Row := fun i => if i=35 then !x i else x i
def fork (v : Bits) := flip (earlyRow v)
def word (v : Bits) : Nat := Common.template v.b v.c ^^^ v.a.toNat
def changed (v : Bits) := word v ^^^ 2^17
def arrival (v : Bits) : Nat :=
  (other v.b v.c) ^^^ (if v.a then 1 else 0)

variable (v : Bits)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem digits8 : ∀a b c:Bool,∀i:Fin 58,
    (Common.film i.val).testBit (Common.date a b c)=(word ⟨a,b,c⟩).testBit i.val := by
  decide +kernel

private theorem high {z : Nat} (l : z<2^58) (t i : Nat) (h : 58≤i) :
    (Ray.walk z t).testBit i=false := by
  induction t generalizing i with
  | zero => exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) h))
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih i h,ih _ (by omega),ih _ (by omega)]
    rfl

theorem start : Fast.Top (earlyRow v) 18 (word v) := by
  intro i
  rw [earlyRow,Solo.rebase _ _ _ (by omega),
    show Tall.base+(18+↑i-5)=Common.pin+↑i by unfold Tall.base;omega]
  by_cases h : i<58
  · have d : (Solo.phase v+Solo.date v)%Common.span=Common.date v.a v.b v.c := by
      change _ = Common.launch v%Common.span
      unfold Solo.phase Solo.shift Solo.date Common.launch Common.start Common.span
      rw [Nat.mul_add]
      omega
    rw [Common.observed _ _ h,d]
    exact digits8 _ _ _ ⟨i,h⟩
  have p : word v<2^58 := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  rw [Common.top.run,high (by decide) _ _ (by omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem edited : Fast.Top (fork v) 18 (changed v) := by
  intro i
  rw [fork,flip,changed,Nat.testBit_xor,Nat.testBit_two_pow,←start]
  split
  · rw [decide_eq_true (by omega : 17=i),Bool.xor_true]
  rw [decide_eq_false (by omega : 17≠i),Bool.xor_false]

theorem untouched {x y : Row}
    (h : ∀i:Int,1≤i → i≤75 → i≠18 → i≠24 → i≠35 → x i=y i) :
    Solo.strobe x=Solo.strobe y ∧ late x=late y := by
  have a : Solo.low x=Solo.low y := by
    simp only [Solo.low,Solo.pack]
    rw [h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have s : seen (Solo.view x)=seen (Solo.view y) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [seen,List.all_eq_true,beq_iff_eq]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro l
    have z := List.mem_filter.mp l
    have k := List.mem_range.mp z.1
    have r : i≠0 ∧ i≠6 ∧ i≠17 := by simpa [Common.reserved,and_assoc] using z.2
    unfold Solo.view Tall.base
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have g : guard x=guard y := by
    funext w
    rw [guard,guard,test,test,s]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro l
    rw [h _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact ⟨Solo.localTest h,by rw [late,late,steady,steady,correction,correction,a,g,s]⟩

theorem dates :
    Solo.date v<date v ∧ date v<Common.cycle := by
  have e : date v<Common.cycle := by
    rw [←self,whenEq]
    have := (bound v v).2
    omega
  exact ⟨by unfold date delay;omega,e⟩

theorem firstPair : Solo.strobe (earlyRow v)=true ∧ late (earlyRow v)=false ∧
    Solo.strobe (fork v)=true ∧ late (fork v)=false := by
  have p : late (earlyRow v)=false := by
    obtain ⟨l,u⟩ := dates v
    rw [earlyRow,←Bool.not_eq_true,later,Nat.mod_eq_of_lt (by omega : Solo.date v<Common.cycle)]
    omega
  have h := untouched (x:=fork v) (y:=earlyRow v)
    (by intro i _ _ _ _ g;rw [fork,flip,if_neg g])
  exact ⟨(Solo.first v).1,p,h.1.trans (Solo.first v).1,h.2.trans p⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
