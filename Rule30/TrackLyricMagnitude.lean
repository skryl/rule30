import Rule30.DoubleRelayBobbinUniversal
import Rule30.DoubleRelayBobbinWeaveCounterCell
import Rule30.DoubleRelayBobbinWeaveIndex
import Rule30.TwoCM

/-! At entry label zero the first register of the fixed interpreter
is odd. The bit-reversed address of its marker is in the second half.
Every earlier cell depends only on whether its index is zero. -/
namespace Rule30.TrackLyric.Half
open DoubleRelay.Bobbin
open Weave.Counter
open scoped List
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1500

def start (p : Two.CM.Table) (x y : Nat) :=
  Universal.initial (Two.CM.program p) (Two.CM.start p ⟨0,x,y⟩)
def amount (p : Two.CM.Table) (x y : Nat) := (start p x y).x
def rank (p : Two.CM.Table) (x y : Nat) := (amount p x y).log2

theorem formula (p : Two.CM.Table) (x y : Nat) :
    amount p x y=7^Universal.data (Two.CM.program p)*11^x*13^y := by
  simp [amount,start,Universal.initial,Universal.number,Universal.pack,Two.CM.start,Two.CM.index]

private theorem powOdd {a : Nat} (h : a%2=1) (n : Nat) : a^n%2=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

theorem odd (p : Two.CM.Table) (x y : Nat) : amount p x y%2=1 := by
  rw [formula,Nat.mul_mod,Nat.mul_mod (7^_) (11^_) ,powOdd (a:=7) (by decide),
    powOdd (a:=11) (by decide),powOdd (a:=13) (by decide)]

theorem large (p : Two.CM.Table) (x y : Nat) :
    2*Universal.data (Two.CM.program p)+3*x+3*y≤rank p x y := by
  have h := odd p x y
  unfold rank
  apply (Nat.le_log2 (show amount p x y≠0 by omega)).mpr
  rw [formula,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)

def plain (i : Nat) :=
  fresh Universal.entry false (decide (i=0)) (decide (i=0)) false

theorem cell (p : Two.CM.Table) (x y i : Nat) (h : i<2^rank p x y) :
    origin (start p x y) (rank p x y) i=plain i := by
  have g : i≠address (rank p x y) (amount p x y) := by
    rw [address,Weave.Index.reverse,odd,Nat.mul_one]
    omega
  rw [origin,show (start p x y).x=amount p x y from rfl,
    show (start p x y).y=0 from rfl,show (start p x y).pc=Universal.entry from rfl,
    label,label,decide_eq_false g,address,Weave.Index.nil,decide_eq_false (Nat.ne_of_lt h)]
  rfl

theorem arrayPrefix {α : Type} {m n : Nat} {f g : Nat → α}
    (l : m≤n) (same : ∀i,i<m → f i=g i) :
    Weave.Index.array m f <+: Weave.Index.array n g := by
  rw [Weave.Index.array_ext m f g same]
  induction l with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [Weave.Index.array_succ]
    exact ih.trans (List.prefix_append _ _)

theorem lower (p : Two.CM.Table) (x y : Nat) {n : Nat} (h : n≤2^rank p x y) :
    Weave.Index.array n plain <+: encode (start p x y) (rank p x y) := by
  apply arrayPrefix
  · rw [width,Nat.pow_succ];omega
  exact fun i l => (cell p x y i (by omega)).symm

end Rule30.TrackLyric.Half
