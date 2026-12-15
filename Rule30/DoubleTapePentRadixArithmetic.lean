import Rule30.DoubleTapePentRadixStream
import Rule30.DoubleTapePentRewriteStream

/-!
Stationary binary arithmetic at every prefix of a single stream.
All three words below are sampled along one actual orbit. Quotient
digits travel from a distant write back to the same three-site reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
open Prime (Reg Word weight val)
set_option Elab.async false

def digits (p : Program) (i : Nat) : Nat → Word
  | 0 => []
  | n+1 => (p i).bit::digits p (i+1) n

def samples (p : Program) (f : Pass → Row → Bool) (i : Nat) (x : Row) : Nat → Word
  | 0 => []
  | n+1 => f (p i) x::samples p f (i+1) (run x (p i).period) n

def reread (a : Pass) (x : Row) := saved (run x a.period)
def placed (p : Program) (i n : Nat) (d : Bool) := ∀ j, i≤j → j<i+n → (p j).div=d

variable {p : Program} {i n : Nat} {d : Bool} {x : Row} {q : Reg}

theorem digits_length (p : Program) (i n : Nat) : (digits p i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem placed.head (h : placed p i (n+1) d) : (p i).div=d := h i (by omega) (by omega)
theorem placed.tail (h : placed p i (n+1) d) : placed p (i+1) n d :=
  fun j lo hi => h j (by omega) (by omega)

theorem Ready.samples (a : Ready p i x q) (h : placed p i n d) :
    Radix.samples p Pass.incoming i x n=digits p i n ∧
    Radix.samples p Pass.written i x n=Prime.result d (digits p i n) q ∧
    Radix.samples p reread i x n=(if d then Prime.result d (digits p i n) q else digits p i n) := by
  induction n generalizing i x q with
  | zero => cases d <;> exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have e : reread (p i) x=((p i).dest q).1 := congrArg Prod.fst a.step.read
    obtain ⟨u,w,r⟩ := ih a.step h.tail
    rw [Radix.samples,Radix.samples,Radix.samples,digits,u,w,r,Prime.result,a.installed.input,a.pin,
      e,Pass.dest,h.head,(Prime.step d (p i).bit q).2.2.2.1]
    cases d <;> exact ⟨rfl,rfl,rfl⟩

theorem Ready.end_state (a : Ready p i x q) (h : placed p i n d) :
    Ready p (i+n) (run x (elapsed p i n)) (Prime.finish d (digits p i n) q) := by
  induction n generalizing i x q with
  | zero => simpa only [elapsed,Prime.finish,digits,Nat.add_zero,Nat.sub_self,run] using a
  | succ n ih =>
    have z := ih a.step h.tail
    have c := later p (i+1) n
    rw [Pass.dest,h.head] at z
    rw [show elapsed p i (n+1)=(p i).period+elapsed p (i+1) n by
      unfold elapsed
      rw [show i+(n+1)=i+1+n by omega,clock]
      rw [clock] at c
      omega,Rule30.run_add,digits,Prime.finish,show i+(n+1)=i+1+n by omega]
    exact z

theorem Ready.zero_test (a : Ready p i x q) : x (-2)=false ↔ q=Prime.empty := by
  rw [(Rewrite.signal a.2).1,Rewrite.active]
  simp [zero]

theorem Ready.division (a : Ready p i x Prime.empty) (h : placed p i n true) :
    let z := run x (elapsed p i n)
    let X := val (Radix.samples p Pass.incoming i x n)
    let Y := val (Radix.samples p Pass.written i x n)
    3*Y=X+2^n*weight (Radix.read z) ∧
    (z (-2)=false ↔ 3∣X) ∧ Radix.samples p reread i x n=Radix.samples p Pass.written i x n := by
  obtain ⟨u,w,r⟩ := a.samples h
  have e := a.end_state h
  have m := Prime.third (digits p i n) Prime.empty
  rw [show weight Prime.empty=0 by rfl,Nat.add_zero,digits_length] at m
  dsimp only
  rw [u,w,r,e.read,e.zero_test,Prime.divides]
  exact ⟨m,Iff.rfl,rfl⟩

theorem Ready.multiplication (a : Ready p i x Prime.empty) (h : placed p i n false) :
    let z := run x (elapsed p i n)
    let X := val (Radix.samples p Pass.incoming i x n)
    let Y := val (Radix.samples p Pass.written i x n)
    Y+2^n*weight (Radix.read z)=3*X ∧
    (z (-2)=false ↔ 3*X<2^n) ∧ Radix.samples p reread i x n=Radix.samples p Pass.incoming i x n := by
  obtain ⟨u,w,r⟩ := a.samples h
  have e := a.end_state h
  have m := Prime.triple (digits p i n) Prime.empty
  rw [show weight Prime.empty=0 by rfl,Nat.add_zero,digits_length] at m
  dsimp only
  rw [u,w,r,e.read,e.zero_test,(Prime.multiply _).2,digits_length]
  exact ⟨m,Iff.rfl,rfl⟩

def number (k : Nat) (d : Bool) (x : Nat) : Program :=
  fun i => ⟨k,d,decide ((x/2^i)%2=1)⟩

theorem number_digits (k : Nat) (d : Bool) (x i n : Nat) :
    digits (number k d x) i n=Prime.bits n (x/2^i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [digits,ih,Prime.bits,Nat.div_div_eq_div_mul,Nat.pow_succ];rfl

theorem number_clock (k : Nat) (d : Bool) (x n : Nat) :
    clock (number k d x) n=(6684+44*k)*n := by
  induction n with
  | zero => simp [clock]
  | succ n ih => rw [clock,ih,Pass.timing,Nat.mul_succ];rfl

theorem number_third (k x n : Nat) (h : x<2^n) :
    let p := number k true x
    let y := input p Prime.empty
    let z := run y ((6684+44*k)*n)
    (z (-2)=false ↔ 3∣x) ∧ (3∣x → val (samples p reread 0 y n)=x/3) := by
  have a := start (number k true x) Prime.empty
  have b : placed (number k true x) 0 n true := fun _ _ _ => rfl
  have e := (a.end_state b).zero_test
  rw [elapsed,Nat.zero_add,show clock (number k true x) 0=0 by rfl,Nat.sub_zero,number_clock,Prime.divides,
    number_digits,Nat.pow_zero,Nat.div_one,Prime.read_bits _ _ h] at e
  refine ⟨e,fun v => ?_⟩
  have c := Prime.exact_third (Prime.bits n x) (by rwa [Prime.read_bits _ _ h])
  rw [Prime.read_bits _ _ h] at c
  rw [(a.samples b).2.2,number_digits,Nat.pow_zero,Nat.div_one]
  exact c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix
