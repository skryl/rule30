import Rule30.DoubleRelayBobbinUniversalPrimes
import Rule30.TwoQuotientCompile

/-! An ordinary two-counter front end for exponentiating the input.
To multiply the exponent of two by 7 or 11, first distribute each
unit to both scratch exponents S and T. Returning T gives I=i and
S=2*i. Return each S as 3 or 5 units of I. The largest multiplier
in a single order is 32. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal.Raise
open Two
open Universal (pack P X I S T testP testX testI testS testT)
set_option Elab.async false

inductive Phase where
  | seed | pop (b : Bool) | split (b : Bool) | add (b : Bool)
  | close (b : Bool) | done
  deriving DecidableEq, Repr

def alphabet : Quotient.Alphabet Phase where
  list := [.seed,.pop false,.split false,.add false,.close false,
    .pop true,.split true,.add true,.close true,.done]
  all q := by cases q <;> first | decide | (cases ‹Bool› <;> decide)

def scale (b : Bool) : Nat := if b then 5 else 3

def prep : Quotient.Program Phase
  | .seed => some ⟨0,1,.pop false,.done⟩
  | .pop false => some ⟨6,0,.split false,.pop true⟩
  | .pop true => some ⟨10,0,.split true,.done⟩
  | .split b => some ⟨1,14,.split b,.add b⟩
  | .add b => some ⟨4,5,.add b,.close b⟩
  | .close b => some ⟨2,2^(scale b)-1,.close b,.pop b⟩
  | .done => none

def Reach (a b : Quotient.State Phase) := ∃ k,iterateSource (Quotient.next prep) a k=b

theorem Reach.trans {a b c} (g : Reach a b) (h : Reach b c) : Reach a c := by
  obtain ⟨i,u⟩ := g
  obtain ⟨j,v⟩ := h
  exact ⟨i+j,by rw [Quotient.compose,u,v]⟩

private theorem yes {q r : Phase} {x y : Nat} (d a : Nat) (z : Phase) (n : Nat)
    (e : prep q = some ⟨d,a,r,z⟩)
    (l : x=(d+1)*n) (h : y=(a+1)*n) : Reach (q,x) (r,y) := by
  refine ⟨1,?_⟩
  subst x y
  simp [iterateSource,Quotient.next,e,Quotient.Order.eval,Quotient.Order.accept,
    Nat.mul_div_cancel_left]

private theorem no {q z : Phase} {x : Nat} (d a : Nat) (r : Phase)
    (e : prep q = some ⟨d,a,r,z⟩) (h : x%(d+1) ≠ 0) : Reach (q,x) (z,x) := by
  refine ⟨1,?_⟩
  simp [iterateSource,Quotient.next,e,Quotient.Order.eval,Quotient.Order.accept,h]

private theorem distribute (b : Bool) (p x i s t : Nat) :
    Reach (.split b,pack p x 0 i s t) (.add b,pack p x 0 0 (s+i) (t+i)) := by
  induction i generalizing s t with
  | zero => exact no 1 14 (.split b) rfl (by simp [testI])
  | succ i ih =>
    have u : Reach (.split b,pack p x 0 (i+1) s t)
        (.split b,pack p x 0 i (s+1) (t+1)) := by
      apply yes 1 14 (.add b) (pack p x 0 i s t) rfl (I _ _ _ _ _ _)
      rw [S,T]
      omega
    rw [show s+(i+1)=s+1+i by omega,show t+(i+1)=t+1+i by omega]
    exact u.trans (ih _ _)

private theorem combine (b : Bool) (p x i s t : Nat) :
    Reach (.add b,pack p x 0 i s t) (.close b,pack p x 0 (i+t) (s+t) 0) := by
  induction t generalizing i s with
  | zero => exact no 4 5 (.add b) rfl (by simp [testT])
  | succ t ih =>
    have u : Reach (.add b,pack p x 0 i s (t+1))
        (.add b,pack p x 0 (i+1) (s+1) t) := by
      apply yes 4 5 (.close b) (pack p x 0 i s t) rfl (T _ _ _ _ _ _)
      rw [I,S]
      omega
    rw [show i+(t+1)=i+1+t by omega,show s+(t+1)=s+1+t by omega]
    exact u.trans (ih _ _)

private theorem restore (b : Bool) (p x i s : Nat) :
    Reach (.close b,pack p x 0 i s 0) (.pop b,pack p x 0 (i+scale b*s) 0 0) := by
  induction s generalizing i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact no 2 (2^(scale b)-1) (.close b) rfl (by simp [testS])
  | succ s ih =>
    have u : Reach (.close b,pack p x 0 i (s+1) 0)
        (.close b,pack p x 0 (i+scale b) s 0) := by
      apply yes 2 (2^(scale b)-1) (.pop b) (pack p x 0 i s 0) rfl (S _ _ _ _ _ _)
      rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
      simp only [pack,Nat.pow_add]
      ac_rfl
    rw [Nat.mul_succ,show i+(scale b*s+scale b)=i+scale b+scale b*s by omega]
    exact u.trans (ih _)

theorem multiply (b : Bool) (p x i : Nat) :
    Reach (.split b,pack p x 0 i 0 0)
      (.pop b,pack p x 0 ((if b then 11 else 7)*i) 0 0) := by
  have u := distribute b p x i 0 0
  rw [Nat.zero_add] at u
  have v := u.trans (combine b p x 0 i i)
  rw [Nat.zero_add] at v
  have w := v.trans (restore b p x i (i+i))
  rwa [show i+scale b*(i+i)=(if b then 11 else 7)*i by cases b <;> simp [scale] <;> omega] at w

theorem sevens (p x i : Nat) :
    Reach (.pop false,pack p x 0 i 0 0) (.pop true,pack 0 x 0 (7^p*i) 0 0) := by
  induction p generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact no 6 0 (.split false) rfl (by simp [testP])
  | succ p ih =>
    have u : Reach (.pop false,pack (p+1) x 0 i 0 0) (.split false,pack p x 0 i 0 0) :=
      yes 6 0 (.pop true) _ rfl (P _ _ _ _ _ _) (Nat.one_mul _).symm
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact (u.trans (multiply false p x i)).trans (ih (7*i))

theorem elevens (x i : Nat) :
    Reach (.pop true,pack 0 x 0 i 0 0) (.done,pack 0 0 0 (11^x*i) 0 0) := by
  induction x generalizing i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact no 10 0 (.split true) rfl (by simp [testX])
  | succ x ih =>
    have u : Reach (.pop true,pack 0 (x+1) 0 i 0 0) (.split true,pack 0 x 0 i 0 0) :=
      yes 10 0 .done _ rfl (X _ _ _ _ _ _) (Nat.one_mul _).symm
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact (u.trans (multiply true 0 x i)).trans (ih (11*i))

theorem power (p x : Nat) :
    Reach (.seed,pack p x 0 0 0 0) (.done,2^(pack p x 0 0 0 0)) := by
  have u : Reach (.seed,pack p x 0 0 0 0) (.pop false,pack p x 0 1 0 0) :=
    yes 0 1 .done _ rfl (Nat.one_mul _).symm (I _ _ _ _ _ _)
  have v := (u.trans (sevens p x 1)).trans (elevens x (7^p*1))
  simpa [pack,Nat.mul_comm] using v

def width := (Quotient.layout alphabet prep).length+1
def table : Fin width → Instr (Fin width) := Quotient.table alphabet prep
def entry := (Quotient.initial alphabet prep (.seed,0)).pc

theorem prepared (p x : Nat) :
    ∃ k, let t := iterateSource (Two.step table) ⟨entry,pack p x 0 0 0 0,0⟩ k
         stopped table t ∧ t.x=2^(pack p x 0 0 0 0) ∧ t.y=0 := by
  obtain ⟨k,e⟩ := power p x
  refine ⟨Quotient.clock prep (.seed,pack p x 0 0 0 0) k,?_⟩
  have h := Quotient.boundary alphabet prep (.seed,pack p x 0 0 0 0) k
  rw [e] at h
  exact ⟨h.2.2.mpr rfl,h.1,h.2.1⟩

theorem width_eq : width=193 := by decide +kernel

end Rule30.DoubleRelay.Bobbin.Diagonal.Raise
