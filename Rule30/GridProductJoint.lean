import Rule30.GridProductFamily

/-!
A single stationary port, at two consecutive handoff ticks. Treat
its two values as controls in a diagnostic comparison. Vary the
remaining inputs only in the original literal tape. The response has
unbounded Boolean degree even when all unmentioned cells are fixed.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open DelayWord (replace)
open Transit.Integrals (cube flip pascal)

/-- Two consecutive control values at site 1. -/
def test (x : Row) (a b : Bool) := replace (step (replace x 1 a)) 1 b

def joint (m : Nat) (p : Data) (k : Nat) : Family :=
  fun a b w => test (view m p w k) a b

def reads (m : Nat) (p : Data) (k n : Nat) (a b : Bool) (w : Digits) :=
  run (joint m p k a b w) n 1

def sum4 (m : Nat) (p : Data) (k n : Nat) (w : Digits) :=
  reads m p k n false false w ^^ reads m p k n true false w ^^
  reads m p k n false true w ^^ reads m p k n true true w

theorem keep {x y : Row} {i : Int} (h : Rightmost x y i) (e : i≠1) (b : Bool) :
    Rightmost (replace x 1 b) (replace y 1 b) i := by
  constructor
  · rw [replace,replace,if_neg e,if_neg e]
    exact h.1
  intro j l
  rw [replace,replace,h.2 _ l]

theorem both (x : Row) :
    Square (test x false false) (test x true false)
      (test x false true) (test x true true) 2 := by
  have f (y : Row) : Rightmost (replace y 1 false) (replace y 1 true) 1 := by
    constructor
    · simp [replace]
    intro j l
    rw [replace,replace,if_neg (by omega),if_neg (by omega)]
  exact ⟨keep (f x).next (by decide) _,keep (f x).next (by decide) _,f _,f _⟩

theorem cancelled (x : Row) (i : Int) (l : i≤0) :
    mixed (test x false false) (test x true false)
      (test x false true) (test x true true) i=false := by
  rw [mixed,test,test,test,test,replace,replace,replace,replace]
  simp [show i≠1 by omega,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem varied (w : Digits) (k : Nat) : Wire.Head.differs w (flip w k) k := by
  refine ⟨by simp [Transit.Integrals.flip],?_⟩
  intro j l
  rw [Transit.Integrals.flip,if_neg (by omega)]

theorem admissible (m : Nat) (p : Data) (k : Nat) : Inputs (joint m p k) (k+1) := by
  refine ⟨fun w => both _,fun w => cancelled _,?_⟩
  intro a b w s
  have q := varied w (k+1+2*s+1)
  rw [show k+1+2*s+1=k+(2*s+2) by omega] at q
  have f := enters m p (t:=k) (k:=2*s+2) q
  have g := keep (keep f (by omega) a).next (by omega) b
  rw [show k+(2*s+2)=k+1+2*s+1 by omega,
    show -↑(2*s+2:Nat)+1=level (s+1)+1 by unfold level;omega] at g
  exact g

/-- The response returns to the fixed physical site after 2s+1
ticks from the second control. Its s extra arguments are literal
digits k+2, k+4, ..., k+2s of the trailing tape. -/
theorem stationary (m : Nat) (p : Data) (k s : Nat) (w : Digits) :
    cube (k+1) s (sum4 m p k (2*s+1)) w=pascal (s+1) (2*s+1) := by
  have e := signature (admissible m p k) s (2*s+1) w
  have q : response (joint m p k) (2*s+1) (level s)=sum4 m p k (2*s+1) := by
    funext u
    simp only [response,mixed,Ruler.frame,sum4,reads,
      show level s+↑(2*s+1:Nat)=1 by unfold level;omega]
  rwa [full,q] at e

theorem high_bit (h : Nat) :
    pascal (2^h) (2^(h+1)-1)=true := by
  have p := Nat.two_pow_pos h
  have l : (2^(h+1)-1)/2^h=1 := by
    apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] <;> omega
  rw [Transit.Integrals.binary,Nat.testBit_to_div_mod,l]
  decide

/-- Joint degree 2^h+1 at a stationary listener, for every handoff,
on every literal tape. All assignments have the same final date. -/
theorem full_degree (m : Nat) (p : Data) (k h : Nat) (w : Digits) :
    cube (k+1) (2^h-1) (sum4 m p k (2^(h+1)-1)) w=true := by
  have b := Nat.two_pow_pos h
  have f := stationary m p k (2^h-1) w
  rw [show 2^h-1+1=2^h by omega,show 2*(2^h-1)+1=2^(h+1)-1 by rw [Nat.pow_succ];omega,
    high_bit] at f
  exact f

theorem unedited (x : Row) : test x (x 1) (step x 1)=step x := by
  have e (y : Row) : replace y 1 (y 1)=y := by
    funext j
    by_cases h : j=1
    · rw [h,replace,if_pos rfl]
    rw [replace,if_neg h]
  rw [test,e,e]

theorem originals (m : Nat) (p : Data) {w v : Digits} {k : Nat}
    (h : Same w v (k+1)) :
    view m p w k 1=view m p v k 1 ∧
      view m p w (k+1) 1=view m p v (k+1) 1 := by
  constructor <;> unfold view <;> apply light_cone <;> intro i l _ <;>
    exact initial_prefix m p h _ (by omega)

/-- The genuine generated pair is one of the four choices, with the
same values for all the later tape variants used by full_degree. -/
theorem actual_pair (m : Nat) (p : Data) (w : Digits) (j h : Nat) :
    let a := view m p w (2*j) 1
    let b := view m p w (2*j+1) 1
    reads m p (2*j) (2^(h+1)-1) a b w=sample m p w (j+2^h) := by
  dsimp only
  have f : view m p w (2*j+1)=step (view m p w (2*j)) := by
    rw [view,view,←Nat.add_assoc,run]
  rw [f,reads,joint,unedited]
  change run (run (install m p w) (beginTime m+2*j+1)) (2^(h+1)-1) 1=_
  rw [←run_add,sample,tick,show beginTime m+2*j+1+(2^(h+1)-1)=beginTime m+2*(j+2^h) by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos h
    omega]

end Rule30.Grid.Product
