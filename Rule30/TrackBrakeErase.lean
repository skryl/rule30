import Rule30.TrackBrakeCells

/-! The first inactive cycle coincides for a loaded and an unloaded
lane, on the entire 56-cell prefix, and so do all their later cycles. -/
namespace Rule30.TrackBrake

set_option Elab.async false

def back (x : Row) (j : Int) := x (j-16)

theorem back_view (x : Row) (t : Nat) : back (view x t)=view (back x) t := by
  funext j
  induction t generalizing j with
  | zero => rw [start,start]
  | succ t ih =>
    rw [back,tick,tick (back x),←ih,←ih,←ih]
    unfold back
    congr 2 <;> omega

theorem shape (b : Bool) (j : Int) : digit (hit b) j =
    (digit (state b true) (j-16) || decide (j=0)) := by
  rw [show digit (state b true) (j-16)=_ from (shifted (state b true) 16 j).symm]
  by_cases h : 0≤j
  · rw [digit,digit,hit,if_pos h,if_pos h,Nat.testBit_or,
      show (1:Nat).testBit j.toNat=decide (0=j.toNat) by exact Nat.testBit_two_pow (n:=0)]
    simp only [show 0=j.toNat ↔ j=0 by omega]
  rw [digit,digit,if_neg h,if_neg h,decide_eq_false (by omega),Bool.or_false]

theorem collision (b : Bool) (h : Nat) :
    Holds (back (view (lane b (release h)) (release h))) 56 (hit b) := by
  intro j l
  rw [back,shape]
  by_cases a : j<16
  · have q := congrFun (signal b (release h)) (15-j).toNat
    rw [west,command,show -1-↑(15-j).toNat=j-16 by omega] at q
    rw [q,digit,if_neg (by omega),Bool.false_or]
    simp only [show (15-j).toNat=15 ↔ j=0 by omega]
  have v := running b (2*h+1) (j-16) (by omega)
  rw [show phase (2*h+1)=true by simp [phase]] at v
  rw [untouched _ _ _ _ (by omega) (by omega),decide_eq_false (by omega),Bool.or_false]
  exact v

theorem cleared (b : Bool) (h r : Nat) :
    Holds (back (view (lane b (release h)) (clock (2*h+2+r))))
      56 (off (phase (2*h+2+r))) := by
  induction r with
  | zero =>
    rw [Nat.add_zero,show phase (2*h+2)=false by unfold phase;rw [decide_eq_false (by omega)],
      show clock (2*h+2)=release h+84 by unfold release clock;omega,
      again,back_view,←kill b]
    exact (collision b h).after 84
  | succ r ih =>
    rw [←Nat.add_assoc,show clock (2*h+2+r+1)=clock (2*h+2+r)+84 by unfold clock;omega,
      again,back_view,parity,←silent]
    exact ih.after 84

def pulse (b : Bool) (h k : Nat) : Bool := b && decide (k≤2*h+1)

theorem exact_lane (b : Bool) (h k : Nat) :
    read (view (lane b (release h)) (clock k))=record (pulse b h k) (phase k) := by
  by_cases l : k≤2*h+1
  · rw [pulse,decide_eq_true l,Bool.and_true]
    exact running_read _ _ _ (by unfold release clock;omega)
  rw [pulse,decide_eq_false l,Bool.and_false]
  obtain ⟨r,rfl⟩ : ∃r,k=2*h+2+r := ⟨k-(2*h+2),by omega⟩
  exact dark (cleared b h r)

end Rule30.TrackBrake
