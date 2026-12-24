import Rule30.QueueDialGlintReturn

/-! Short circuit the ordered comparison at its first mismatch.
Against any one snapshot, even a variable number of rays gives
at most two raw samples per tick on average. Each extension site
is checked at most once in the entire run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def touches (x : Row) (s t : Nat) (ray : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if cell x t (ray a) = cell x s (ray a) then
      1+touches x s t ray (a+1) n else 1

theorem short (x : Row) (s t : Nat) (ray : Nat → Nat) (i : Nat)
    (h : cell x t (ray i)≠cell x s (ray i)) (a n : Nat) (e : a≤i) :
    touches x s t ray a n ≤ i+1-a := by
  induction n generalizing a with
  | zero => rw [touches];omega
  | succ n ih =>
    rw [touches]
    by_cases f : a=i
    · subst a;rw [if_neg h];omega
    have := ih (a+1) (by omega)
    split <;> omega

def weight (n : Nat) : Nat :=
  if n=0 then 0 else weight (n/2)+n%2
termination_by n
decreasing_by omega

theorem even (n : Nat) : weight (2*n)=weight n := by
  by_cases f : n=0
  · subst n;rfl
  rw [weight,if_neg (by omega),show 2*n/2=n by omega,show 2*n%2=0 by omega,Nat.add_zero]

theorem odd (n : Nat) : weight (2*n+1)=weight n+1 := by
  rw [weight,if_neg (by omega),show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]

theorem budget (d i k : Nat) (e : d=2^i*(2*k+1)) :
    i+1+weight d=2+weight (d-1) := by
  induction i generalizing d with
  | zero =>
    rw [e,Nat.pow_zero,Nat.one_mul,odd,Nat.add_sub_cancel,even];omega
  | succ i ih =>
    let y := 2^i*(2*k+1)
    have l : 0<y := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have h : d=2*y := by rw [e,Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    have := ih y rfl
    rw [h,show 2*y-1=2*(y-1)+1 by omega,even,odd]
    omega

variable (w : Word)

def total (s : Nat) (size : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => total s size d + touches (seed w) s (s+(d+1)) (depth w) 0 (size (d+1))

theorem amortized (s : Nat) (size : Nat → Nat) (t : Nat) :
    total w s size t + weight t ≤ 2*t := by
  induction t with
  | zero => rw [total,weight];simp
  | succ t ih =>
    obtain ⟨i,k,g⟩ := Ruler.decompose (t+1) (by omega)
    have a := short (seed w) s (s+(t+1)) (depth w) i (offset w s _ i k g).1 0 (size (t+1))
      (Nat.zero_le _)
    have e := budget (t+1) i k g
    rw [Nat.add_sub_cancel] at e
    rw [total];omega

theorem reach (t z : Nat) (h : pick (seed w) t z) :
    z≤Anchor.span w+2*t := by
  have l : 0<t := by
    cases t with
    | zero => have f := h.1;simp [change] at f
    | succ => omega
  obtain ⟨i,k,g⟩ := Ruler.decompose _ l
  have f : 2^i≤t := by rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  rw [unique _ _ _ _ h (selected w _ _ _ g)]
  have := Anchor.upper w i;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
