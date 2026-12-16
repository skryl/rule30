import Rule30.DoubleRelayBobbinShiftEdit

/-! The left bank supplies exactly one new bit each pass. The right
bank retains its entire previous value and receives that bit at its
low end. One table implements a binary shift, another continually
renews the source of nonperiodic transfers. -/
namespace Rule30.DoubleRelay.Bobbin.Shift
set_option Elab.async false

def serial (a : Nat) (jump out : Bool → Bool → Bool) : Control :=
  ⟨a,jump,fun _ _ => 0,fun p q => (out p q).toNat,fun _ => 2⟩

def plain (a : Nat) := serial a (fun _ q => q) (fun _ q => q)
def right := plain 0
def grow := plain 2
def carry := serial 0 (fun p q => p && q) (fun p q => p ^^ q)
def source (x y : Nat) (pc : Bool := false) : State := ⟨x,y,pc,false⟩

theorem low_eq (x : Nat) : (low x).toNat=x%2 := by
  by_cases h : x%2=1 <;> simp [low,h] <;> omega

theorem test (x : Nat) : low x=x.testBit 0 := by
  rw [low,Nat.testBit_to_div_mod]
  simp

theorem move (a : Nat) (s : State) :
    turn (plain a) s=
      ⟨(a+1)*(s.x/2)+a*(s.x%2),2*s.y+s.x%2,low s.x,low s.x⟩ := by
  simp [turn,plain,serial,low_eq]

theorem moved (s : State) :
    turn right s=⟨s.x/2,2*s.y+s.x%2,low s.x,low s.x⟩ := by
  rw [right,move];simp

theorem xBits (s : State) (k : Nat) :
    (state right s k).x=s.x/2^k := by
  induction k with
  | zero => simp [state]
  | succ k ih => rw [state,moved];simp only [ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem previous (a : Nat) (jump out : Bool → Bool → Bool) (s : State) (k : Nat) :
    let c := serial a jump out
    (state c s (k+1)).y/2=(state c s k).y ∧
    (state c s (k+1)).y.testBit 0=out (state c s k).pc (low (state c s k).x) := by
  dsimp only
  rw [state,←test]
  generalize state (serial a jump out) s k=v
  simp only [turn,serial]
  cases h : out v.pc (low v.x) <;> simp [low] <;> omega

theorem saved (a : Nat) (jump out : Bool → Bool → Bool) (s : State) (k j : Nat) :
    let c := serial a jump out
    (state c s (k+1+j)).y.testBit j=out (state c s k).pc (low (state c s k).x) := by
  dsimp only
  induction j with
  | zero => exact (previous a jump out s k).2
  | succ j ih =>
    rw [Nat.add_succ,Nat.testBit_succ,(previous a jump out s _).1,ih]

theorem upper (a : Nat) (jump out : Bool → Bool → Bool) (s : State) (k : Nat) :
    (state (serial a jump out) s k).y/2^k=s.y := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,←Nat.div_div_eq_div_mul,(previous a jump out s _).1,ih]

theorem transferBit (s : State) (k j : Nat) :
    (state right s (k+1+j)).y.testBit j=s.x.testBit k := by
  have a : (state right s (k+1+j)).y.testBit j=low (state right s k).x :=
    saved 0 (fun _ q => q) (fun _ q => q) s k j
  rw [a,xBits,test,Nat.testBit_div_two_pow,Nat.zero_add]

theorem increment (s : State) (k : Nat) :
    let z := state carry s k
    z.x+z.pc.toNat=(s.x+s.pc.toNat)/2^k := by
  dsimp only
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,←ih,state]
    generalize state carry s k=v
    simp only [turn,carry,serial]
    cases v.pc <;> by_cases a : v.x%2=1 <;> simp [low,a] <;> omega

theorem incrementBit (s : State) (k j : Nat) :
    (state carry s (k+1+j)).y.testBit j=(s.x+s.pc.toNat).testBit k := by
  have a : (state carry s (k+1+j)).y.testBit j=
      ((state carry s k).pc ^^ low (state carry s k).x) :=
    saved 0 (fun p q => p && q) (fun p q => p ^^ q) s k j
  have d : low ((s.x+s.pc.toNat)/2^k)=(s.x+s.pc.toNat).testBit k := by
    rw [test,Nat.testBit_div_two_pow,Nat.zero_add]
  rw [a,←d,←increment]
  generalize state carry s k=v
  cases v.pc <;> by_cases h : v.x%2=1 <;> simp [low,h] <;> omega

theorem growth (s : State) (k : Nat) :
    (state grow s k).x=Eight.value Eight.grow s.x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,Eight.value,Eight.expansion,←ih]
    generalize state grow s k=v
    rw [grow,move]
    dsimp only
    omega

theorem decision (s : State) (k : Nat) :
    low (state grow s k).x=Eight.decision Eight.grow s.x k := by
  rw [growth];rfl

theorem remembered (s : State) (k j : Nat) :
    (state grow s (k+1+j)).y.testBit j=Eight.decision Eight.grow s.x k := by
  rw [←decision]
  exact saved 2 (fun _ q => q) (fun _ q => q) s k j

theorem changing (s : State) (h : 0<s.x) (u p : Nat) (l : 0<p) :
    ∃k≥u,∀j,(state grow s (k+p+1+j)).y.testBit j≠(state grow s (k+1+j)).y.testBit j := by
  obtain ⟨k,v,e⟩ := Eight.aperiodic s.x h u p l
  exact ⟨k,v,fun j => by rw [remembered,remembered];exact e⟩

theorem prescribe (y m : Nat) (f : Nat → Bool) :
    ∃x,0<x ∧ x≤2^m ∧ ∀k<m,∀j,(state grow (source x y) (k+1+j)).y.testBit j=f k := by
  obtain ⟨x,a,b,d⟩ := Eight.choose f m
  exact ⟨x,a,b,fun k v j => by rw [remembered];exact d k v⟩

end Rule30.DoubleRelay.Bobbin.Shift
