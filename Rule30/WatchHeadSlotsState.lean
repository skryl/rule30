import Rule30.WatchHeadSlotsPrice

/-!
At a visit d slots of the restored low prefix are still being counted.
A positive visit sets the next low bit of the phase. At equality one
ordinary block clears a run of low bits and reveals the next free slot.
-/
namespace Rule30.HeadSlots

structure State where
  slots : Nat
  gap : Nat

def start (u v h : Nat) : State :=
  ⟨2^(u-v+1)*(h+1)-1,u-v⟩

namespace State

def u (s : State) (n : Nat) := price s.slots+plus n-minus n
def v (s : State) (n : Nat) := s.u n-s.gap
def zero (s : State) := decide (s.gap=0)
def phase (s : State) := s.slots+1-2^s.gap
def blocks (s : State) := 2^(s.gap-1)
def ticks (s : State) := 46*s.blocks
def next (s : State) : State :=
  if s.gap=0 then ⟨s.slots+2^free s.slots,free s.slots⟩
  else ⟨s.slots,s.gap-1⟩

def visit (s : State) : Nat → State
  | 0 => s
  | k+1 => (s.visit k).next

def elapsed (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => s.elapsed k+(s.visit k).ticks

structure Valid (s : State) (n : Nat) : Prop where
  prefixOnes : ∃ m,s.slots+1=2^(s.gap+1)*(m+1)
  paid : s.gap+minus n≤price s.slots+plus n

variable {s : State} {n : Nat}

theorem initial (a b h : Nat) (e : b≤a) :
    let s := start a b h
    let k := origin a (price s.slots)
    s.Valid k ∧ s.u k=a ∧ s.v k=b ∧
      ∀ i,s.slots.testBit (s.gap+1+i)=h.testBit i := by
  have g := offset a (price (start a b h).slots)
  dsimp only
  refine ⟨⟨⟨h,?_⟩,by have : (start a b h).gap=a-b := rfl;omega⟩,by unfold u;omega,?_,?_⟩
  · have := Nat.mul_pos (Nat.two_pow_pos (a-b+1)) (show 0<h+1 by omega)
    simp only [start];omega
  · have : (start a b h).gap=a-b := rfl
    unfold v u
    omega
  intro i
  let j := a-b+1
  have p := Nat.two_pow_pos j
  change (2^j*(h+1)-1).testBit (j+i)=h.testBit i
  rw [Nat.mul_succ,show 2^j*h+2^j-1=2^j*h+(2^j-1) by omega,
    Nat.testBit_two_pow_mul_add h (by omega) (j+i),if_neg (by omega),show j+i-j=i by omega]

theorem Valid.identity (h : s.Valid n) :
    s.v n+s.gap=s.u n ∧ s.zero=decide (s.u n=s.v n) := by
  have := h.paid
  unfold zero v u
  exact ⟨by omega,by rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega⟩

theorem Valid.factor (h : s.Valid n) : ∃ m,s.phase=2^s.gap*(2*m+1) := by
  obtain ⟨m,g⟩ := h.prefixOnes
  rw [Nat.pow_succ,Nat.mul_assoc,show 2*(m+1)=2*m+1+1 by omega,
    Nat.mul_succ (2^s.gap) (2*m+1)] at g
  exact ⟨m,by unfold phase;omega⟩

theorem Valid.limit (h : s.Valid n) : s.gap+1≤free s.slots := by
  obtain ⟨_,g⟩ := h.prefixOnes
  exact higher g

theorem Valid.rank (h : s.Valid n) : low s.phase=s.gap ∧ s.phase+2^s.gap=s.slots+1 := by
  obtain ⟨m,g⟩ := h.factor
  obtain ⟨k,z⟩ := h.prefixOnes
  rw [Nat.pow_succ,Nat.mul_succ] at z
  exact ⟨by rw [g,least],by unfold phase;omega⟩

theorem Valid.advance (h : s.Valid n) : s.next.Valid n := by
  have d := h.paid
  rw [next]
  split
  · obtain ⟨k,g⟩ := index s.slots
    refine ⟨⟨k,?_⟩,?_⟩
    · dsimp only
      rw [Nat.mul_succ,←Nat.mul_assoc] at g
      rw [Nat.pow_succ,Nat.mul_succ]
      omega
    dsimp only
    rw [charge]
    omega
  obtain ⟨k,g⟩ := h.prefixOnes
  refine ⟨⟨2*k+1,?_⟩,by dsimp only;omega⟩
  dsimp only
  rw [show s.gap-1+1=s.gap by omega,g,Nat.pow_succ,Nat.mul_assoc,
    show 2*(k+1)=2*k+1+1 by omega]

theorem Valid.clock (h : s.Valid n) : s.next.phase=s.phase+s.blocks := by
  have a := h.rank.2
  rw [next]
  split
  next e => simp [phase,blocks,e];omega
  next e =>
    have g : 2^s.gap=2^(s.gap-1)*2 := by rw [←Nat.pow_succ,show (s.gap-1).succ=s.gap by omega]
    change s.slots+1-2^(s.gap-1)=s.phase+2^(s.gap-1)
    omega

theorem Valid.waiting (h : s.Valid n) (e : 0<s.gap) :
    s.next.slots=s.slots ∧ s.next.gap=s.gap-1 ∧
    s.next.u n=s.u n ∧ s.next.v n=s.v n+1 := by
  have a := h.paid
  rw [next,if_neg (by omega)]
  simp only [v,u,true_and]
  omega

theorem Valid.issue (h : s.Valid n) (e : s.gap=0) :
    s.next.slots=s.slots+2^free s.slots ∧ s.next.gap=free s.slots ∧
    s.next.u n=s.u n+free s.slots ∧ s.next.v n=s.v n := by
  have := h.paid
  rw [next,if_pos e]
  simp only [u,v,charge,e,true_and]
  omega

theorem elapsed_bound (s : State) (k : Nat) : 46*k≤s.elapsed k := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    have : 0<(s.visit k).blocks := Nat.two_pow_pos _
    rw [elapsed,ticks]
    omega

end State
end Rule30.HeadSlots
