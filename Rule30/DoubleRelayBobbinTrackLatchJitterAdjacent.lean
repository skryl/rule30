import Rule30.DoubleRelayBobbinTrackLatchJitterNibble

/-! Recover every adjacent duration in a stream of retained dates.
The sole saved integer contains the preceding noisy date at a learned
resolution. Its valuation also recovers skipped-command counts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
open HiddenTile.Ivy.Fifo (Word line)
open Missing (valuation)
set_option Elab.async false

def shift (s : Bool) (d : Nat) := if s then (if high d then 1 else 3) else 0

def update (s : Bool) (x t : Nat) :=
  let d := measure x t
  pack (valuation d-shift s d+s.toNat) t

def state (s : Bool) (g : Nat → Nat) : Nat → Nat
  | 0 => pack (281+s.toNat) (g 0)
  | i+1 => update s (state s g i) (g (i+1))

def gap (s : Bool) (g : Nat → Nat) (i : Nat) := measure (state s g i) (g (i+1))

def spacing (s : Bool) (g : Nat → Nat) (i : Nat) :=
  (valuation (state s g (i+2))-valuation (state s g (i+1)))/3

def budget (s : Bool) (p : CTS.Program) (r : Nat → Nat) (e i : Nat) :=
  (if i<2 then 281 else level p r e (i-2))+s.toNat

def Accurate (s : Bool) (p : CTS.Program) (r : Nat → Nat) (e : Nat) (f g : Nat → Nat) :=
  ∀i,Close (budget s p r e i) (f i) (g i)

structure Valid (s : Bool) (p : CTS.Program) (r : Nat → Nat) (e : Nat)
    (f : Nat → Nat) : Prop where
  rank : 284≤Missing.rank p
  ordered : ∀i,r i<r (i+1)
  signal : ∀i,∃m,f (i+1)=f i+2^(level p r e i+shift s (f (i+1)-f i))*(2*m+1)

variable {p : CTS.Program} {s : Bool} {r f g : Nat → Nat} {a e i : Nat}

theorem resolution (h : Valid s p r e f) (i : Nat) :
    budget s p r e i≤budget s p r e (i+1) ∧
    budget s p r e (i+1)+3≤level p r e i+shift s (f (i+1)-f i) := by
  have a := h.rank
  have b := Missing.ordered h.ordered (i-2) (i+1-2) (by omega)
  have c := h.ordered (i+1-2)
  have d : s.toNat≤shift s (f (i+1)-f i) := by
    cases s <;> simp [shift] <;> split <;> omega
  unfold budget level
  by_cases t : i=0
  · subst i
    rw [if_pos (by decide),if_pos (by decide)]
    omega
  rw [if_neg (show ¬i+1<2 by omega)]
  rw [show i+1-2+1=i by omega] at c
  split <;> omega

theorem measured (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    measure (pack (budget s p r e (i+1)) (g i)) (g (i+1))=f (i+1)-f i ∧
    valuation (f (i+1)-f i)=level p r e i+shift s (f (i+1)-f i) := by
  obtain ⟨m,k⟩ := h.signal i
  obtain ⟨a,b⟩ := resolution h i
  have w : f (i+1)-f i=2^(level p r e i+shift s (f (i+1)-f i))*(2*m+1) := by omega
  refine ⟨round (weaken (u i) a) (u (i+1)) (by omega) ?_,?_⟩
  · rw [w]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 b) _
  exact (congrArg valuation w).trans (Missing.odd _ _ (by omega))

theorem aligned (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    state s g i=pack (budget s p r e (i+1)) (g i) := by
  cases i with
  | zero => rfl
  | succ i =>
    have ih := aligned h u i
    obtain ⟨v,w⟩ := measured h u i
    rw [state,ih,update,v,w,Nat.add_sub_cancel,budget,if_neg (by omega)]
    rfl

theorem recovered (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    gap s g i=f (i+1)-f i := by
  rw [gap,aligned h u]
  exact (measured h u i).1

theorem learned (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    valuation (state s g (i+1))=level p r e i+s.toNat := by
  rw [aligned h u,pack,Missing.odd _ _ (by omega),budget,if_neg (by omega)]
  rfl

theorem count (h : Valid s p r e f) (u : Accurate s p r e f g) (i : Nat) :
    spacing s g i=r (i+1)-r i := by
  rw [spacing,learned h u,learned h u]
  unfold level
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent
