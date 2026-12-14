import Rule30.TransitLagWrite
import Rule30.TransitInstructionProgram

/-!
The address-line results apply on the physical five-tick clock to
any fixed mixture of raw data and program selectors. Taking a slower
clock also permits a pair of lower operations to recur unchanged.
-/
namespace Rule30.Transit.Lag
open Arithmetic (Tape)
open Center (Edge)
open Ruler.Tapped.Flow (Bits Digital)
open Front (Rays)
open Instruction (beat current flags Pair Block Op)

def bank (x : Row) (p : Nat) (r : Nat → Int) (i k : Nat) (mode : Tape) : Bits :=
  fun t u =>
    let s := k+p*2^i*t
    if mode u then (current x (r (i+u)-2) s).shear else beat x s (r (i+u))

variable {x : Row} {p : Nat} {r : Nat → Int} {a b j : Int}

theorem digital (h : Rays x p r) (i k : Nat) (mode : Tape) :
    Digital (bank x p r i k mode) := by
  intro u t
  rw [bank,bank]
  have e : k+p*2^i*(t+2^u)=k+p*2^i*t+p*2^(i+u) := by
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_assoc p (2^i) (2^u),← Nat.pow_add]
  have q := Instruction.change h (i+u) (k+p*2^i*t)
  have yes := (show ∀ a b : Bool, a≠b → a= !b by decide)
  simp only [e]
  split
  · exact yes _ _ (flags.change q).1
  exact yes _ _ q.1

/-- The lower receiver continues to see the same data and instructions
at each launch of the higher bank. -/
theorem parallel (h : Rays x p r) {i k : Nat} (left : r i<j) {v : Block} {f g : Op}
    (pair : Pair (beat x k) j 5 v f g) (mode : Tape) :
    Digital (bank x p r i k mode) ∧
      ∀ t, Pair (beat x (k+p*2^i*t)) j 5 v f g := by
  refine ⟨digital h i k mode,fun t => ?_⟩
  have eq (u : Int) (l : j≤u) : beat x (k+p*2^i*t) u=beat x k u := by
    simpa only [Instruction.Signal.data_eq,Nat.add_zero] using
      Instruction.stay h i k t (show r i<u by omega) (.data 0)
  have data : Instruction.read (beat x (k+p*2^i*t)) j=v := by
    rw [← pair.1,Instruction.read,Instruction.read,eq _ (by omega),eq _ (by omega)]
  rw [← data]
  exact pair.transfer (fun u l _ => (eq u (by omega)).symm)

/-- Two specified lower raw addresses as operands, controlling the next
physical instruction flag at address n. The unused raw bits between
them have a fixed context, while higher raw bits remain free. -/
theorem select (h : Rays x 1 r) {u v n : Nat} (lt : u<v) (hi : v<n) :
    ∃ aux l m z, ∀ s q (tail : Tape) w, n<w → ∃ k, k<2^w ∧ ∀ d,
      let t := k+2^w*d
      (∀ j, j<n → beat x t (r j)=branch aux u v s q j) ∧
      (∀ j, n<j → j<w → beat x t (r j)=tail j) ∧
      (current x (r n-2) t).shear=tail n ∧
      (current x (r n-2) (t+1)).shear=(tail n ^^ (z ^^ ((s ^^ l) && (q ^^ m)))) := by
  let mode := fun j => decide (j=n)
  obtain ⟨aux,l,m,z,choose⟩ := operation (digital h 0 0 mode) lt hi
  refine ⟨aux,l,m,z,fun s q tail w big => ?_⟩
  obtain ⟨k,small,run⟩ := choose s q tail w big
  refine ⟨k,small,fun d => ?_⟩
  obtain ⟨low,upper,last⟩ := run d
  exact ⟨fun j b => by simpa [bank,mode,Nat.ne_of_lt b] using low j b,
    fun j b c => by simpa [bank,mode,Nat.ne_of_gt b] using upper j (by omega) c,
    by simpa [bank,mode] using upper n (by omega) big,by simpa [bank,mode] using last⟩

/-- A single unbounded, closed register on every nonempty finite seed.
All address choices work on that same seed. -/
theorem memory (e : Edge x a) (stop : ∀ i>b, x i=false) :
    ∃ r, Rays x 1 r ∧ ∀ mode,
      let f := bank x 1 r 0 0 mode
      Digital f ∧ (∀ t, advance f (f t)=f (t+1)) ∧
      ∀ i j n, i<j → j<n → Gate f i j n := by
  obtain ⟨r,h,_⟩ := Front.finite e stop 1 (by decide)
  refine ⟨r,h,fun mode => ?_⟩
  have u := digital h 0 0 mode
  exact ⟨u,advance.follows u,fun _ _ _ l b => operation u l b⟩

end Rule30.Transit.Lag
