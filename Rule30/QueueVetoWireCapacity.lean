import Rule30.QueueVetoWirePrefix
import Rule30.WatchHeadCanalDiagonalPlate
import Rule30.Cascade

/-! How many distinct suffixes can one interface receive on
a fixed clock? Count only free data taps, plus the available
wall phases. The station position may also vary. -/
namespace Rule30.QueueVeto.Wire
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock)
open Pulse (Word)
open Frontier.Diagonal (fieldAt same bit)

variable {c : Clock} {x : Nat → Row} {w : Nat → Word} {p : Word}
  {N k m r : Nat}

def Distinct (w : Nat → Word) (N : Nat) := ∀ i j,i<j → j<N → w i≠w j
def Separates (c : Clock) (x : Nat → Row) (N r : Nat) :=
  ∀ i j,i<j → j<N → (∀ a≥r,x i (c.tap a)=x j (c.tap a)) → False

open Queue.Binary in
theorem binaryFamily (a : Distinct w N)
    (h : ∀ i<N,parse c m (x i) k (p++w i)=true)
    (l : ∀ i<N,(p++w i).length≤capacity c m k) :
    Separates c x N (k+p.length+1) := by
  intro i j e g t
  exact a i j e g (binaryTail (h i (by omega)) (h j g) (l _ (by omega)) (l _ g)
    (fun q u _ => t q u))

theorem queueFamily (a : Distinct w N)
    (h : ∀ i<N,c.parse (x i) k (p++w i)=true) :
    Separates c x N (k+3*p.length+1) := by
  intro i j e g t
  exact a i j e g (queueTail (h i (by omega)) (h j g) (fun q u _ => t q u))

def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | s+1 => 2*pack f s+(f s).toNat

theorem sized (f : Nat → Bool) (s : Nat) : pack f s<2^s := by
  induction s with
  | zero => simp [pack]
  | succ s ih =>
    rw [pack,Nat.pow_succ]
    cases f s <;> simp [Bool.toNat] <;> omega

private theorem read {f g : Nat → Bool} {s : Nat} (h : pack f s=pack g s)
    (i : Nat) (l : i<s) : f i=g i := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [pack,pack] at h
    by_cases e : i=s
    · rw [e]
      cases a : f s <;> cases b : g s <;> simp [a,b,Bool.toNat] at h ⊢ <;> omega
    apply ih _ (by omega)
    cases a : f s <;> cases b : g s <;> simp [a,b,Bool.toNat] at h <;> omega

/-- All taps after the first f are prescribed by one of P labels. -/
theorem Separates.bound (h : Separates c x N r) (f P : Nat) (label : Nat → Nat)
    (a : ∀ i,label i<P)
    (t : ∀ i j,i<N → j<N → label i=label j →
      ∀ z≥r+f,x i (c.tap z)=x j (c.tap z)) : N≤2^f*P := by
  let bits (i s : Nat) := x i (c.tap (r+s))
  let code (i : Nat) := pack (bits i) f+2^f*label i
  have small (i : Nat) : code i<2^f*P := by
    have u := Nat.mul_le_mul_left (2^f) (show label i+1≤P from a i)
    rw [Nat.mul_succ] at u
    have v := sized (bits i) f
    unfold code
    omega
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨i,j,g,l,q⟩ := Cascade.duplicate _ code small
  have z := congrArg (fun u : Nat => u%2^f) q
  simp only [code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sized _ f)] at z
  have u : label i=label j := by
    unfold code at q
    rw [z] at q
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel q)
  apply h i j g (by omega)
  intro y hy
  by_cases d : r+f≤y
  · exact t i j (by omega) (by omega) u y d
  have v := read z (y-r) (by omega)
  simpa only [bits,show r+(y-r)=y by omega] using v

private theorem oriented {d : Int} {y : Row} {s : Nat}
    (h : Lower y d s) (i : Int) (l : i≤d) :
    y i=bit (i-(d+41*↑s)) := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=d-↑j := ⟨(d-i).toNat,by omega⟩
  rw [h,←fieldAt]
  congr 1
  omega

theorem Separates.moving (h : Separates c x N r) (f : Nat)
    (d : Nat → Int) (s : Nat → Nat)
    (l : ∀ i<N, c.tap (r+f)≤d i) (a : ∀ i<N, Lower (x i) (d i) (s i)) :
    N≤2^f*533 := by
  apply h.bound f 533 (fun i => ((d i+41*↑(s i))%533).toNat) (by intro i;dsimp;omega)
  intro i j p q e z g
  have u : c.tap z≤c.tap (r+f) := by
    rcases Nat.eq_or_lt_of_le g with rfl|y
    · exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing y)
  rw [oriented (a i p) _ (Int.le_trans u (l i p)),oriented (a j q) _ (Int.le_trans u (l j q))]
  apply same
  omega

theorem Separates.station (h : Separates c x N r) (f : Nat)
    (d : Int) (s : Nat → Nat)
    (l : c.tap (r+f)≤d) (a : ∀ i<N, Lower (x i) d (s i)) :
    N≤2^f*13 := by
  apply h.bound f 13 (fun i => s i%13) (by intro i;dsimp;omega)
  intro i j p q e z g
  have u : c.tap z≤c.tap (r+f) := by
    rcases Nat.eq_or_lt_of_le g with rfl|y
    · exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing y)
  rw [oriented (a i p) _ (Int.le_trans u l),oriented (a j q) _ (Int.le_trans u l)]
  apply same
  omega

end Rule30.QueueVeto.Wire
