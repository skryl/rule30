import Rule30.BobbinRelayShadow
import Rule30.RingOrbit

/-!
The two gate outcomes select genuinely different trajectories. On a
blank suffix one is the single-high orbit shifted by two rays. The
other is that orbit one tick ahead. Both descriptions hold at every
tick, throughout the downstream region.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow
open RingScan
set_option Elab.async false

def shifted (s : Tape) : Tape
  | 0 | 1 => false
  | i+2 => s i

theorem move (s : Tape) (t : Nat) :
    steps (shifted s) t=shifted (steps s t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [steps,ih,steps]
    funext i
    match i with
    | 0 | 1 | 2 | 3 => simp [push,shifted]
    | _+4 => rfl

theorem low : load false false dark=shifted spike := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => simp [load,shifted,spike,dark]

theorem high : load true true dark=push spike := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => simp [load,push,spike,dark]

def output (a b : Bool) (t : Nat) : Tape := atTime (load a b dark) t

theorem timing (a b : Bool) (t i : Nat) (hi : 3 ≤ i) :
    output a b t i =
      if a && b then atTime spike (t+1) i else atTime spike t (i-2) := by
  simp only [output,run_eq,equal a b dark t i hi]
  cases h : a && b
  · rw [low,move]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2,shifted]
    simp
  · rw [high,show t+1=1+t by omega,steps_add]
    rfl

theorem sample (a b : Bool) (d n i : Nat)
    (hn : n+1 ≤ d) (lo : 3 ≤ i) (hi : i < d) :
    output a b (date d (n+1)) i =
      if a && b then passes spike n i else passes spike (n+1) (i-2) := by
  have p : d < 2^d := Nat.lt_two_pow_self
  rw [timing _ _ _ _ lo,show date d (n+1)+1=date d n by unfold date;omega,
    observe _ d n i (by omega) hi,observe _ d (n+1) (i-2) hn (by omega)]

/-- Before each sufficiently large power-of-two return a whole interval
of rays emits the NAND in parallel. -/
theorem write (a b : Bool) (d i : Nat) (lo : 3 ≤ i) (hi : i < d) :
    run (row (load a b dark)) (2^d-1) (↑(2^d-1:Nat)-↑i)=(!(a && b)) := by
  have e := sample a b d 0 i (by omega) lo hi
  rw [passes,passes,passes,RingScan.first,spike,white,decide_eq_false (by omega : i ≠ 0)] at e
  cases a <;> cases b <;> simpa [output,date,atTime,Cascade.frame] using e

def tick (n : Nat) := time 1 (2+(n+1))
def width (n : Nat) := capacity 1 (2+(n+1))
def view (a b : Bool) (n : Nat) := output a b (tick n)

theorem order (n : Nat) : tick n<tick (n+1) := ordered 1 _

theorem reads (a b : Bool) (n i : Nat) (lo : 3 ≤ i) (hi : i < width n) :
    view a b n i =
      if a && b then single.tape n i else single.tape (n+1) (i-2) := by
  exact sample a b (width n) (2+n) i
    (by have := enough 1 (2+(n+1)); unfold width;omega) lo hi

theorem space (n : Nat) :
    single.edge (n+1)+4*single.size n+4 < width n := by
  have m := lone.ample (n+1)
  simp only [Setup.width,Setup.pass,show lone.start=0 from rfl,Nat.zero_add] at m
  have a := edge_order single (show n+1 ≤ n+1+1 by omega)
  have z := (ring single n).small
  have u := edge_step single n
  have f := edge_step single (n+1)
  have b := sufficient single n
  change single.edge (n+1+1)+2+4*single.size (n+1)+
      2*single.size (n+1)*(n+1)+2*single.size (n+1)+2 < width n at m
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Shadow
