import Rule30.WatchHeadChipValue

/-! A second observer on the very same Boolean pulse. It detects
first exhaustion of an unbounded signed balance. Here we verify all
nine-bit windows below a slope through a single card. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

open Quad.Glider (Hops ticks safe extend after)

/-- Number of possible starts inside a cone, including the eight
extra cells below each card. -/
def starts (w t : Nat) := w-2-1924*t/1351

def off (x : Row) (j : Int) (w t d : Nat) :=
  ∀ s<d,∀ i<starts w (t+s),¬Has (frame x s) (j+↑i) 9 429

def check (w t n a : Nat) : Bool :=
  let u := starts w t
  decide (u≤243 ∧ (u=0 ∨ u+8≤n)) &&
    (scan a 8 &&& (a >>> 8) &&& ones u == 0)

variable {x : Row} {j : Int} {w t n a d : Nat}

theorem blankAt (h : Has x j n a) (c : check w t n a=true)
    (i : Nat) (l : i<starts w t) : ¬Has x (j+↑i) 9 429 := by
  intro b
  have p : ∀ k : Fin 8,(429:Nat).testBit k.val=(173:Nat).testBit k.val := by decide +kernel
  rw [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  have u : starts w t+8≤n := by have := c.1;omega
  have e : ∀ k<9,a.testBit (i+k)=(429:Nat).testBit k := by
    intro k m
    rw [h _ (by omega),b _ m,Int.natCast_add,Int.add_assoc]
  have s := matchAt a 8 i (by have := c.1;omega)
    (fun k m => (e k (by omega)).trans (p ⟨k,m⟩))
  have v : (a >>> 8).testBit i=true := by
    rw [Nat.testBit_shiftRight,Nat.add_comm,e _ (by decide)]
    decide
  have r := congrArg (fun z : Nat => z.testBit i) c.2
  simp [Nat.testBit_and,s,v,l] at r

def segment (w t n a : Nat) : Nat → Bool
  | 0 => true
  | d+1 => check w t n a && segment w (t+1) (n-2) (update 1 a) d

theorem segmentOff (h : Has x j n a) (size : 2*d≤n)
    (ok : segment w t n a d=true) : off x j w t d := by
  induction d generalizing n a t x with
  | zero => exact fun _ l => by omega
  | succ d ih =>
    rw [segment,Bool.and_eq_true] at ok
    intro s m
    cases s with
    | zero =>
      rw [origin,Nat.add_zero]
      exact blankAt h ok.1
    | succ s =>
      have y : Has (frame x 1) j (n-2) (update 1 a) :=
        after h 1 (by omega)
      rw [show s+1=1+s by omega,add,←Nat.add_assoc]
      exact ih y (by omega) ok.2 s (by omega)

def verify (w t n a : Nat) : Hops → Bool
  | [] => true
  | (d,k)::r => safe n a d k && segment w t n a d &&
    verify w (t+d) (n-2*d+k) (evolve (a &&& ones n) d) r

theorem verified {r : Hops} (h : Has x j n a) (ok : verify w t n a r=true) :
    off x j w t (ticks r) := by
  induction r generalizing x t n a with
  | nil => exact fun _ l => by rw [ticks] at l;omega
  | cons e r ih =>
    rcases e with ⟨d,k⟩
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    have fit : 2*d≤n := by
      have c := ok.1.1
      rw [safe,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1
    intro s l
    rw [ticks] at l
    by_cases a : s<d
    · exact segmentOff h fit ok.1.2 s a
    rw [show s=d+(s-d) by omega,add,←Nat.add_assoc]
    exact ih (extend h ok.1.1) ok.2 (s-d) (by omega)

end Rule30.HeadGauge
