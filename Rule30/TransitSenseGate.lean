import Rule30.TransitSenseRepeat
import Rule30.TransitSenseCompile
import Rule30.TransitFrontRegister
import Rule30.TransitLagGate

/-!
Choose raw input rays 0 through m-1 and any boundary n≥m. A single receiver program works
for all 2^m words and returns a literal Boolean function of full degree
at one full source return. Consequently this same program senses every
address and admits a signed AND on every pair by fixing other inputs.
The statements concern ordinary encoded phases. Cells between raw
input rays may also vary with the chosen word.
-/
namespace Rule30.Transit.Sense
open Arithmetic (Tape)
open Ruler (frame)
open Ruler.Tapped.Flow (Bits Digital)
open Lag (full)

variable {x : Row} {r : Nat → Int} {m n : Nat}

def bits (x : Row) (r : Nat → Int) : Bits := fun t i => frame x t (r i)

theorem digital (h : Front.Rays x 1 r) : Digital (bits x r) := by
  intro i k
  simpa only [Nat.one_mul,bits] using h.flip i k

/-- Encode a word by its unique phase below 2^(n+1), with fixed upper bits. -/
def encode (x : Row) (r : Nat → Int) (n m : Nat) (c : Tape) (w : Tape) :=
  Front.find x 1 r 0 0 (fun i => if i<m then w i else c i) (n+1)

theorem stored (h : Front.Rays x 1 r) (n m : Nat) (c : Tape) (w : Tape) :
    encode x r n m c w < 2^(n+1) ∧
    ∀ i, i ≤ n → bits x r (encode x r n m c w) i = if i<m then w i else c i := by
  have e := h.finds 0 0 (n+1) (fun i => if i<m then w i else c i)
  exact ⟨e.1,fun i hi => by simpa [Front.sample,bits,encode] using e.2 i (by omega)⟩

theorem literal (h : Front.Rays x 1 r) (n m : Nat) (c : Tape) (w : Tape)
    (d : Nat) (y : Tape) (z : Bool) (l i : Nat) (hi : i≤n) :
    frame (patch x (r n) d y z (encode x r n m c w)) (2^(n+1)*l) (r i) =
      if i<m then w i else c i := by
  have lo : r n≤r i := by
    by_cases eq : i=n
    · simp [eq]
    exact Int.le_of_lt (h.earlier (by omega))
  have e := (level h n).source d y z (encode x r n m c w) 0 l (r i) lo
  rw [Nat.zero_add,Nat.add_zero] at e
  exact e.trans ((stored h n m c w).2 i hi)

theorem full_sum (m : Nat) (u v : Controlled.Test) (w : Tape) :
    full m (fun y => u y ^^ v y) w = (full m u w ^^ full m v w) := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    rw [full,full,full,← ih]
    congr 2
    funext y
    exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d))
      by decide) _ _ _ _

/-- Full mixed derivative over the m designated raw input bits. -/
def parity (x : Row) (r : Nat → Int) (n m : Nat) (c : Tape) (f : Time.Line) :=
  full m (fun w => f (encode x r n m c w)) (bits x r 0)

theorem parity.linear (x : Row) (r : Nat → Int) (n m : Nat) (c : Tape) (u v : Time.Line) :
    parity x r n m c (Time.sum u v) = (parity x r n m c u ^^ parity x r n m c v) :=
  full_sum m (fun w => u (encode x r n m c w)) (fun w => v (encode x r n m c w)) _

/-- The indicated derivative of the distant column behaves as carry m. -/
def virtual (x : Row) (r : Nat → Int) (n m : Nat) : Bits := fun t i =>
  if i=m then Time.diff (signal x (r n)) (2^n-2^m) t else bits x r t i

theorem virtual.digital (h : Front.Rays x 1 r) (le : m≤n) :
    Digital (virtual x r n m) := by
  intro i k
  by_cases eq : i=m
  · subst i
    have hp : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) le
    have t : Time.diff (Time.diff (signal x (r n)) (2^n-2^m)) (2^m) k=true := by
      rw [← Time.diff_add,Nat.sub_add_cancel hp,Time.frobenius,signal,signal,(level h n).flip]
      simp
    rw [Time.frobenius] at t
    rw [virtual,virtual,if_pos rfl,if_pos rfl]
    exact (show ∀ u v : Bool, (u ^^ v)=true → u= !v by decide) _ _ t
  rw [virtual,virtual,if_neg eq,if_neg eq]
  exact Sense.digital h i k

theorem parity.top (h : Front.Rays x 1 r) (le : m≤n) (c : Tape) :
    parity x r n m c (Time.diff (Time.change (signal x (r n))) (2^n-2^m)) = true := by
  let v := virtual x r n m
  have e : (fun w => Time.diff (Time.change (signal x (r n))) (2^n-2^m)
      (encode x r n m c w)) = Lag.lookup (bits x r) v m := by
    funext w
    have a : Arithmetic.Agree m (bits x r (encode x r n m c w)) w :=
      fun i hi => by rw [(stored h n m c w).2 i (by omega),if_pos hi]
    rw [← Lag.lookup.low (bits x r) v m _ _ a,
      Lag.lookup.toggles (digital h) (virtual.digital h le),
      ← Time.diff_one,Time.diff]
    simp only [v,Capture.Relation.delta,virtual,if_pos rfl,Time.change]
    exact Bool.xor_comm _ _
  rw [parity,e]
  exact Lag.lookup.odd (digital h) (virtual.digital h le) m

def depth (n m : Nat) := 2^n+2^m-1

def program (x : Row) (r : Nat → Int) (n m : Nat) (c : Tape) :=
  compile (parity x r n m c) (frame x) (r n) (2^n-2^m) (depth n m)

def runGate (x : Row) (r : Nat → Int) (n m : Nat) (c : Tape) (l : Nat) : Controlled.Test :=
  fun w => output x (r n) (depth n m) (program x r n m c) false
    (2^(n+1)+period n (depth n m)*l) (encode x r n m c w)

/-- The same installed program handles every word, without an
external XOR or a data-dependent choice of observation time. -/
theorem odd (h : Front.Rays x 1 r) (le : m≤n) (c : Tape) (l : Nat) :
    full m (runGate x r n m c l) (bits x r 0)=true := by
  have hp : 2^m ≤ 2^n := Nat.pow_le_pow_right (by decide) le
  have hm := Nat.two_pow_pos m
  have e : 2^(n+1) = 2^n+2^n := by rw [Nat.pow_succ,Nat.mul_two]
  have z : 0<depth n m := by unfold depth;omega
  have q : depth n m+(2^n-2^m+1)=2^(n+1) := by unfold depth;omega
  unfold runGate
  rw [(level h n).sense]
  exact compile.output z q (parity.linear x r n m c) (parity.top h le c)

/-- Every selected pair of inputs supplies a signed AND on the same
receiver by choosing a fixed logical context for the other inputs. -/
theorem gates (h : Front.Rays x 1 r) (le : m≤n) (c : Tape) :
    (∀ i, i<m → ∃ w, ∀ l, Controlled.Exact.delta i (runGate x r n m c l) w=true) ∧
    ∀ i j, i<j → j<m → ∃ w b e z, ∀ l, Lag.Polar (runGate x r n m c l) w i j b e z := by
  have p := odd h le c 0
  have eq (l : Nat) : runGate x r n m c l = runGate x r n m c 0 := by
    unfold runGate
    rw [(level h n).sense,(level h n).sense]
  constructor
  · intro i lt
    obtain ⟨w,e⟩ := Lag.essential p lt
    exact ⟨w,fun l => by rw [eq];exact e⟩
  intro i j lt high
  obtain ⟨w,b,e,z,f⟩ := Lag.gate p lt high
  exact ⟨w,b,e,z,fun l => by rw [eq];exact f⟩

end Rule30.Transit.Sense
