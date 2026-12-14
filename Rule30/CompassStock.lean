import Rule30.CompassCuts

/-!
Four short transitions use the very same periodic stock. Its phase is
measured at the first position of the stored word. The first two bits
of the incoming stock remain accurate throughout each transition at
its far boundary.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

def bit (j : Int) :=
  (863665196630573900275863889223 : Nat).testBit (j%101).toNat

def stock (t : Nat) (j : Int) := bit (95+j+11*t)

theorem bit.same {i j : Int} (h : i%101=j%101) : bit i=bit j := by
  unfold bit
  rw [h]

theorem stock.next (t : Nat) (j : Int) :
    stock (t+1) j=(stock t j ^^ (stock t (j+1) || stock t (j+2))) := by
  let k : Fin 101 := ⟨((95+j+11*t)%101).toNat,by omega⟩
  have e : (k.val : Int)=(95+j+11*t)%101 := by dsimp [k];omega
  have h (u : Fin 101) :
      bit (u.val+11)= (bit u.val ^^ (bit (u.val+1) || bit (u.val+2))) := by
    decide +revert +kernel
  unfold stock
  rw [bit.same (j:=k.val+11) (by omega),h,
    bit.same (i:=95+j+11*t) (j:=k.val) (by omega),
    bit.same (i:=95+(j+1)+11*t) (j:=k.val+1) (by omega),
    bit.same (i:=95+(j+2)+11*t) (j:=k.val+2) (by omega)]

theorem stock.shift (a t : Nat) (j : Int) : stock (820*a+t) (j-940*a)=stock t j := by
  unfold stock
  apply bit.same
  omega

def Head (s : Form) (y : Row) (b : Int) := Mark s.group s.span s.word y b

def Aligned (s : Form) (a : Nat) (b : Int) : Prop :=
  (95+b+11*a)%101=s.phase

def Before (kick : Bool) (s : Form) (y : Row) (a : Nat) (b : Int) : Prop :=
  Aligned s a b ∧ Head s y b ∧
  ∀ j<b, y j=(stock a j ^^ (kick && decide (j+1=b)))

def Lane := Before false

def Clean (y : Row) (a n : Nat) (b : Int) : Prop :=
  ∀ t<n, ∀ j<b+2, frame y t j=stock (a+t) j

namespace Leg
variable {l : Leg} {a : Nat} {b : Int} {y : Row}

theorem positive (l : Leg) : 0<l.width := by cases l <;> decide

theorem align (e : Aligned l.src a b) :
    Aligned l.dst (a+l.dt) (b-l.width) := by
  cases l <;> simp [Aligned,src,dst,width,dt,Form.phase] at * <;> omega

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

private theorem strip (l : Leg) (i : Fin l.width) :
    l.seed.testBit i=((bit (l.src.phase-l.width+i.val)) ^^
      (l.change && decide (i.val+1=l.width))) := by
  cases l <;> decide +revert +kernel

private theorem columns (l : Leg) (t : Fin l.dt) (i : Fin 2) :
    l.drive.testBit (2*t.val+i.val)=bit (l.src.phase-l.width+i.val+11*t.val) := by
  cases l <;> decide +revert +kernel

private theorem layout (l : Leg) :
    LowEq (l.seed >>> l.width) l.src.word l.src.span ∧
    LowEq (evolve l.seed l.dt) l.dst.word l.dst.span ∧
    l.dst.span≤l.outWidth := by
  cases l <;> decide +kernel

theorem entry (h : Before l.change l.src y a b) :
    Mark l.src.group (l.width+l.src.span) l.seed y (b-l.width) := by
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases small : i<l.width
    · have p := strip l ⟨i,small⟩
      have e := h.1
      unfold Aligned at e
      simp only at p
      rw [h.2.2 _ (by omega),p,stock,bit.same
        (j:=l.src.phase-l.width+i) (by omega)]
      by_cases last : i+1=l.width
      · simp [last,show b-↑l.width+i+1=b by omega]
      simp [last,show b-↑l.width+i+1≠b by omega]
    have u := h.2.1.1 (i-l.width) (by omega)
    rw [show b+↑(i-l.width:Nat)=b-l.width+i by omega,
      ← (layout l).1.read _ (by omega),Nat.testBit_shiftRight,
      show l.width+(i-l.width)=i by omega] at u
    exact u
  · rw [show b-↑l.width+↑(l.width+l.src.span:Nat)=b+l.src.span by omega]
    exact h.2.1.2

theorem exit (h : Mark l.dst.group l.outWidth (evolve l.seed l.dt) y b) :
    Head l.dst y b := by
  refine ⟨fun i hi => (h.1 i (Nat.lt_of_lt_of_le hi (layout l).2.2)).trans
    ((layout l).2.1.read _ hi),?_⟩
  cases l
  · exact h.2
  · exact h.2
  · exact ⟨0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  · exact h.2

theorem travel (l : Leg) (h : Before l.change l.src y a b) :
    Lane l.dst (frame y l.dt) (a+l.dt) (b-l.width) ∧
    Clean y a l.dt (b-l.width) := by
  obtain ⟨last,trace⟩ := l.certificate _ _ (entry h)
  have pos := positive l
  have edge (t : Nat) (lt : t<l.dt) (i : Nat) (lo : i<2) :
      frame y t (b-l.width+i)=stock (a+t) (b-l.width+i) := by
    have e := h.1
    unfold Aligned at e
    rw [trace _ lt _ lo,Nat.testBit_shiftRight,columns l ⟨t,lt⟩ ⟨i,lo⟩,stock]
    apply bit.same
    simp only
    omega
  have lower (t : Nat) (le : t≤l.dt) (j : Int) (lo : j<b-l.width) :
      frame y t j=stock (a+t) j := by
    induction t generalizing j with
    | zero =>
      simp only [origin,Nat.add_zero,h.2.2 _ (show j<b by omega),decide_eq_false
        (show j+1≠b by omega),Bool.and_false,Bool.xor_false]
    | succ t ih =>
      have prev (k : Int) (hk : k<b-l.width+2) : frame y t k=stock (a+t) k := by
        by_cases low : k<b-l.width
        · exact ih (by omega) _ low
        have d := edge t (by omega) (k-(b-l.width)).toNat (by omega)
        rwa [show b-↑l.width+↑(k-(b-l.width)).toNat=k by omega] at d
      rw [add,tick,prev _ (by omega),prev _ (by omega),prev _ (by omega),
        ← Nat.add_assoc,stock.next]
  constructor
  · refine ⟨align h.1,exit last,fun j lo => ?_⟩
    simp [lower _ (Nat.le_refl _) j lo]
  · intro t lt j lo
    by_cases low : j<b-l.width
    · exact lower _ (by omega) j low
    have d := edge t lt (j-(b-l.width)).toNat (by omega)
    rwa [show b-↑l.width+↑(j-(b-l.width)).toNat=j by omega] at d

end Leg

end Rule30.Rotor.Front.Pair.Compass
