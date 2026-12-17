import Rule30.TrackBrakePulse

/-! Schedule one and only one western collision. Its timing is an input to
the construction. Its shape and timing are independent of the data bit. -/
namespace Rule30.TrackBrake

set_option Elab.async false

abbrev West := Nat → Bool

def undo (w : West) : West
  | 0 => false
  | 1 => false
  | n+2 => w n ^^ (undo w (n+1) || undo w n)

def prior (w : West) : Nat → West
  | 0 => w
  | t+1 => undo (prior w t)

theorem undo_blank {w : West} {k : Nat} (h : ∀ n,n<k → w n=false)
    (n : Nat) (l : n<k+2) : undo w n=false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 => rw [undo,ih (n+1) (by omega) (by omega),ih n (by omega) (by omega),h n (by omega)];rfl

theorem prior_blank (w : West) (t n : Nat) (l : n<2*t) : prior w t n=false := by
  induction t generalizing n with
  | zero => omega
  | succ t ih => rw [prior];exact undo_blank ih n (by omega)

def west (x : Row) (n : Nat) := x (-1-↑n)

theorem southwest (x : Row) (n : Nat) : west (view x 1) n=
    localRule (west x (n+2)) (west x (n+1)) (west x n) := by
  rw [west,tick,start]
  unfold west
  congr 2 <;> omega

theorem prior_exact {w : West} {x : Row} {t : Nat} (e : west x=prior w t) :
    west (view x t)=w := by
  induction t generalizing x with
  | zero => rw [start];exact e
  | succ t ih =>
    rw [Nat.add_comm,again]
    apply ih
    funext n
    rw [southwest,e,prior,undo,localRule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def command : West := fun n => decide (n=15)

def lane (b : Bool) (T : Nat) (j : Int) : Bool :=
  if j<0 then prior command T (-1-j).toNat else decide (j=0) && b

theorem signal (b : Bool) (T : Nat) : west (view (lane b T) T)=command := by
  apply prior_exact
  funext n
  rw [west,lane,if_pos (by omega),show (-1-(-1-(n:Int))).toNat=n by omega]

theorem simple (b : Bool) (T : Nat) (j : Int) (h : -2*T≤j) :
    lane b T j=digit b.toNat j := by
  rw [lane,digit]
  by_cases a : j<0
  · rw [if_pos a,if_neg (by omega),prior_blank _ _ _ (by omega)]
  rw [if_neg a,if_pos (by omega)]
  cases b
  · simp
  rw [Bool.toNat_true,show (1:Nat)=2^0 by decide,Nat.testBit_two_pow]
  simp [show 0=j.toNat ↔ j=0 by omega,show j.toNat=0 ↔ j=0 by omega]

theorem untouched (b : Bool) (T t : Nat) (j : Int) (e : t≤T) (l : 0≤j) :
    view (lane b T) t j=view (digit b.toNat) t j := by
  have g : ∀i,j-2*t≤i → i≤j → lane b T (0+i)=digit b.toNat i := by
    intro i a _
    rw [Int.zero_add,simple _ _ _ (by omega)]
  simpa using cone g

end Rule30.TrackBrake
