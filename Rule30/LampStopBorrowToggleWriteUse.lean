import Rule30.LampStopBorrowToggleWriteSerial

/-!
Every digit has two raw argument ports and one raw answer register.
In propagation slots that answer drives the later computation on the
same installation. A diagnostic replacement of just its generated
copy changes the arithmetic entering all remaining slots. This
characterizes the resulting detector over every tick.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
open Finite (install)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x : Row} {v : List Op} {s sub : Bool} {w a b n : Nat}

theorem index (h : Fits x (install (serial sub w a b ++ v) s)) (l : n≤w) :
    Fits (run x (1152*n))
      (install (serial sub (w-n) (a/2^n) (b/2^n) ++ v) (run x (1152*n) (-19))) := by
  induction n with
  | zero =>
    have y := Finite.raw h 0 (by omega)
    rw [Nat.mul_zero,run] at y
    rw [Nat.mul_zero,run,y,Nat.sub_zero,Nat.pow_zero,Nat.div_one,Nat.div_one]
    exact h
  | succ n ih =>
    have y := ih (by omega)
    rw [show w-n=w-(n+1)+1 by omega,serial,List.append_assoc] at y
    have z := next y
    have m := Finite.raw z 0 (by omega)
    rw [Nat.mul_zero,run] at m
    rw [Nat.mul_succ,run_add,Nat.pow_succ,←Nat.div_div_eq_div_mul,
      ←Nat.div_div_eq_div_mul,m]
    exact z

theorem ports (h : Fits x (install (serial sub w a b ++ v) s)) (l : n<w) :
    run x (1152*n+144) (-25)=a.testBit n ∧
    run x (1152*n+432) (-25)=b.testBit n ∧
    run x (1152*n+576) (-19)=(a.testBit n ^^ b.testBit n ^^ run x (1152*n) (-19)) ∧
    run x (1152*n+1008) (-25)=sub := by
  have y := index h (n:=n) (by omega)
  rw [show w-n=w-(n+1)+1 by omega,serial,List.append_assoc,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.zero_add] at y
  rw [run_add,run_add x (1152*n) 432,run_add x (1152*n) 576,run_add x (1152*n) 1008]
  exact raw y

theorem used (h : Fits x (install (serial sub w a b ++ v) s)) (l : n<w)
    (p : passes sub (a.testBit n) (b.testBit n)=true) :
    run x (1152*n+718) (-10)=run x (1152*n+576) (-19) := by
  have y := index h (n:=n) (by omega)
  rw [show w-n=w-(n+1)+1 by omega,serial,List.append_assoc,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.zero_add] at y
  rw [run_add,run_add x (1152*n) 576]
  exact driving y p

def alter (x : Row) (n : Nat) (d : Bool) :=
  HiddenTile.Relay.put (run x (1152*n+718)) (-10) d

theorem edited (h : Fits x (install (serial sub w a b ++ [.read]) s)) (l : n<w)
    (p : passes sub (a.testBit n) (b.testBit n)=true)
    (r : a<2^w) (u : b<2^w) (d : Bool) (t : Nat) :
    Probe.detector.fires (run (alter x n d) t) ↔
      1152*n+718+t=1152*w+96 ∧
      flag sub (w-(n+1)) (a/2^(n+1)) (b/2^(n+1)) ((!d) ^^ sub) := by
  have y := index h (n:=n) (by omega)
  rw [show w-n=w-(n+1)+1 by omega,serial,List.append_assoc,
    Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.zero_add,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←Nat.pow_succ] at y
  rw [alter,run_add x (1152*n) 718]
  change Probe.detector.fires (run (replace (run x (1152*n)) d) t) ↔ _
  by_cases z : t<434
  · exact ⟨fun e => (muted y p d z e).elim,fun e => by omega⟩
  have small (c : Nat) (e : c<2^w) : c/2^(n+1)<2^(w-(n+1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←Nat.pow_add,show w-(n+1)+(n+1)=w by omega]
    exact e
  rw [show t=434+(t-434) by omega,run_add,alarm (steer y p d) (small a r) (small b u)]
  exact and_congr (by omega) Iff.rfl

/-- Equal higher digits transmit the lower comparison. They can be arbitrary,
    and the lower digits need not agree. Every such answer copy decides the
    very same unscheduled detector. -/
theorem decides (h : Fits x (install (serial true w a b ++ [.read]) s)) (l : n<w)
    (e : a/2^n=b/2^n) (r : a<2^w) (u : b<2^w) :
    (run x (1152*n+718) (-10)=true ↔ a<b+s.toNat) ∧
    ∀d t, Probe.detector.fires (run (alter x n d) t) ↔
      1152*n+718+t=1152*w+96 ∧ d=true := by
  have p : passes true (a.testBit n) (b.testBit n)=true := by
    rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,e]
    cases decide (b/2^n%2=1) <;> rfl
  have z (d : Bool) (t : Nat) :
      Probe.detector.fires (run (alter x n d) t) ↔
      1152*n+718+t=1152*w+96 ∧ d=true := by
    rw [edited h l p r u d t,flag,if_pos rfl,Nat.pow_succ,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,e]
    cases d <;> simp
  refine ⟨?_,z⟩
  let k := 1152*n+718
  let d := run x k (-10)
  have eq : alter x n d=run x k := by
    funext j
    rw [alter,HiddenTile.Relay.put]
    split
    · rename_i m
      subst j;rfl
    rfl
  have g : k+(1152*w+96-k)=1152*w+96 := by unfold k;omega
  have q := z d (1152*w+96-k)
  rw [eq,←run_add,g,alarm h r u,flag,if_pos rfl,and_iff_right rfl,and_iff_right rfl] at q
  exact q.symm

end Rule30.LampStop.Borrow.Toggle.Write.Arithmetic.Pair
