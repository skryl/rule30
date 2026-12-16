import Rule30.PentaTollEastStrikeGridFifoEchoPath

/-! An input-independent motion with speed 0, 1 or 2. Early in a
dyadic epoch the observer stands still, then it catches up to the
right-going ray at speed 2. At all other times its speed is 1. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Walk
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 680

def width (g j : Nat) := j-g
def amount (g j p : Nat) := min p (2*width g j-p)
def lag (g t : Nat) := amount g t.log2 (offset t)
def shift (g t : Nat) := t-lag g t
def paused (g t : Nat) := offset t<width g t.log2

variable {t j g p : Nat}

theorem room (j : Nat) : 2*j≤2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    cases j with
    | zero => decide
    | succ => omega

theorem window (a : t≠0) : lead t≤t ∧ t<2*lead t := by
  have z := (Nat.log2_lt a).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at z
  exact ⟨(Nat.le_log2 a).mp (Nat.le_refl _),by unfold lead;omega⟩

theorem epoch (b : 2^j≤t) (e : t<2*2^j) : t.log2=j := by
  have u := Nat.two_pow_pos j
  have a : t≠0 := by omega
  have := (Nat.le_log2 a).mpr b
  have := (Nat.log2_lt a).mpr (show t<2^(j+1) by rw [Nat.pow_succ];omega)
  omega

theorem limit (g t : Nat) : lag g t≤t ∧ lag g t≤t.log2 := by
  unfold lag amount width offset
  omega

theorem close (g t : Nat) : shift g t≤t ∧ t≤shift g t+t.log2 := by
  have := limit g t
  unfold shift
  omega

theorem tomorrow (g t : Nat) : lag g (t+1)=amount g t.log2 (offset t+1) := by
  by_cases a : t=0
  · rw [a,Nat.zero_add,lag,show (1:Nat).log2=0 by exact epoch (by decide) (by decide),
      Nat.log2_zero]
    unfold amount width
    omega
  have u := window a
  by_cases b : t+1<2*lead t
  · have r := epoch (j:=t.log2) (t:=t+1) (Nat.le.step u.1) b
    have s : offset (t+1)=offset t+1 := by
      rw [offset,offset,lead,lead,r]
      unfold lead at u
      omega
    rw [lag,r,s]
  have e : 2^(t.log2+1)=t+1 := by
    unfold lead at b u
    rw [Nat.pow_succ]
    omega
  have r := epoch (j:=t.log2+1) (t:=t+1) (by omega) (by omega)
  have s : offset (t+1)=0 := by rw [offset,lead,r,e,Nat.sub_self]
  have d := room t.log2
  rw [lag,s]
  unfold amount width offset lead
  unfold lead at b u
  omega

theorem fixed (h : paused g t) : shift g t=lead t ∧ shift g (t+1)=shift g t := by
  have a : t≠0 := by
    intro e
    rw [paused,e,Nat.log2_zero,width] at h
    omega
  have := window a
  unfold paused width at h
  rw [shift,shift,tomorrow]
  unfold lag amount width offset at *
  omega

theorem moving (h : ¬paused g t) :
    shift g (t+1)=shift g t+1 ∨ shift g (t+1)=shift g t+2 := by
  have := limit g t
  rw [shift,shift,tomorrow]
  unfold paused at h
  unfold lag amount at *
  omega

theorem speed (g t : Nat) : shift g t≤shift g (t+1) ∧ shift g (t+1)≤shift g t+2 := by
  by_cases b : paused g t
  · rw [(fixed b).2];omega
  have := moving b
  omega

theorem park (g p j : Nat) (l : g+p<j) :
    paused g (2^j+p) ∧ offset (2^j+p)=p ∧ shift g (2^j+p)=2^j := by
  have a := Nat.lt_two_pow_self (n:=j)
  have r := epoch (j:=j) (t:=2^j+p) (by omega) (by omega)
  have d : lead (2^j+p)=2^j := by rw [lead,r]
  have e : offset (2^j+p)=p := by rw [offset,d,Nat.add_sub_cancel_left]
  have z : paused g (2^j+p) := by rw [paused,width,r,e];omega
  exact ⟨z,e,(fixed z).1.trans d⟩

theorem exact (h : paused g t) :
    g+offset t<t.log2 ∧ t=2^t.log2+offset t := by
  unfold paused width at h
  have a : t≠0 := by intro e;rw [e,Nat.log2_zero] at h;omega
  have := (window a).1
  refine ⟨by omega,?_⟩
  exact (Nat.add_sub_of_le this).symm

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Walk
