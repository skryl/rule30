import Rule30.BobbinBoardWindow

/-! Empty launch dates on a binary queue versus the comparison
receiver's deadline. The offset needed for any chosen date is exact. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open Watched (alarm)
set_option Elab.async false

def price (l k : Nat) := 26*(9+4*(2^l+k))
def horizon (j l k : Nat) := j+(price l k).log2
def needed (j l i : Nat) := (2^(i-j)+103-(234+104*2^l))/104
def emptyDate (i : Nat) := 65536*(2^i*5)
def deadline (j l k : Nat) := 130*((65536*2^j)*(9+4*(2^l+k)))+461
def commandBudget (e : Encoding) (w : List Bool) :=
  Nat.log2 (13*rightEnd e w/1310720)

theorem feasible (j l k i : Nat) :
    i≤horizon j l k ↔ 2^(i-j)≤price l k := by
  have h : price l k≠0 := by unfold price;omega
  rw [horizon,←Nat.le_log2 h]
  omega

theorem minimum (j l k i : Nat) :
    i≤horizon j l k ↔ needed j l i≤k := by
  rw [feasible,needed,price]
  omega

theorem timely (j l k i : Nat) :
    emptyDate i<deadline j l k ↔ i≤horizon j l k := by
  have f : 2^i≤2^j*price l k ↔ 2^(i-j)≤price l k := by
    by_cases h : i<j
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt h)
      have y := Nat.le_mul_of_pos_right (2^j) (show 0<price l k by unfold price;omega)
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h),Nat.pow_zero]
      exact iff_of_true (Nat.le_trans z y) (by unfold price;omega)
    have a : 2^i=2^j*2^(i-j) := by rw [←Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [a]
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos j),Nat.mul_le_mul_left _⟩
  rw [feasible,←f,price,emptyDate,deadline,Nat.mul_assoc 65536 (2^j),
    Nat.mul_left_comm (2^j) 26]
  omega

theorem shortOffset (j l k : Nat) (a : 4≤l) (b : k≤2^l) :
    horizon j l k=j+l+6 ∨ horizon j l k=j+l+7 := by
  have z := Nat.pow_le_pow_right (by decide : 0<2) a
  have p : j+l+6≤horizon j l k := by
    rw [feasible,price,show j+l+6-j=l+6 by omega,Nat.pow_add,show (2^6:Nat)=64 from rfl]
    omega
  have q : ¬ j+l+8≤horizon j l k := by
    rw [feasible,price,show j+l+8-j=l+8 by omega,Nat.pow_add,show (2^8:Nat)=256 from rfl]
    omega
  omega

theorem bySpan {e : Encoding} {w : List Bool} {r i t : Nat}
    (last : Last (e.row w) r) (f : 4*t<13*r) (g : emptyDate i<t) :
    i≤commandBudget e w := by
  have := beforeEnd last
  rw [emptyDate] at g
  have h : 2^i≤13*rightEnd e w/1310720 := by omega
  exact (Nat.le_log2 (by have := Nat.two_pow_pos i;omega)).mpr h

/-- A simulation with no premature alarm has taken at most as many
source steps as physical ticks when the detector fires. -/
theorem byEvent {C : Type} {next : C → C} {done : C → Prop} {det : Detector}
    (s : Simulation next done det) {c : C} {x : Row} {t : Nat}
    (rel : s.Rel c x) (event : det.fires (run x t)) :
    ∃ i,i≤t ∧ done (iterateSource next c i) := by
  induction t using Nat.strongRecOn generalizing c x with
  | ind t ih =>
    by_cases h : done c
    · exact ⟨0,Nat.zero_le _,h⟩
    obtain ⟨k,v,r,q⟩ := s.advance rel h
    have l := Nat.le_of_not_gt (fun u => q t u event)
    have a : det.fires (run (run x k) (t-k)) := by
      rw [←run_add,Nat.add_sub_of_le l]
      exact event
    obtain ⟨j,b,g⟩ := ih _ (by omega) r a
    exact ⟨j+1,by omega,g⟩

theorem sourceBudget {C : Type} {next : C → C} {done : C → Prop}
    (s : Simulation next done alarm) {c : C} {e : Encoding} {w : List Bool}
    (rel : s.Rel c (e.row w)) (a : Prompt (e.row w)) :
    Halts next done c ↔ ∃ i,i≤budget e w ∧ done (iterateSource next c i) := by
  refine ⟨fun h => ?_,fun ⟨i,_,q⟩ => ⟨i,q⟩⟩
  obtain ⟨t,u,f⟩ := (bounded a).mp ((s.correct rel).mp h)
  obtain ⟨i,l,p⟩ := byEvent s rel f
  exact ⟨i,Nat.le_trans l u,p⟩

end Rule30.ForwardLoom.Bobbin.BoardBound
