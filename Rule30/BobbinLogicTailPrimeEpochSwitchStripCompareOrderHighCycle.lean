import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighForce

/-! Eight certified prefixes carry an interior binary counter. The
three digits are literal bits at depths 1, 16 and 111. The entrance
itself moves three physical cells west per five ticks. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (ray)

def shape (p : Fin 8) : Block :=
  match p.val with
  | 0 => ⟨114,0x3aa2967e92a138579de32d7354af6⟩
  | 1 => ⟨115,0x58107f76da5048c5f6e1066b91d23⟩
  | 2 => ⟨114,0x319403018dbab0f9a978bc393caf6⟩
  | 3 => ⟨114,0x3378df666848dc3719dcb325f9d23⟩
  | 4 => ⟨114,0xda2967e92a138579de32d7354af6⟩
  | 5 => ⟨114,0x3c107f76da5048c5f6e1066b91d23⟩
  | 6 => ⟨114,0xd9403018dbab0f9a978bc393caf6⟩
  | _ => ⟨114,0x1678df666848dc3719dcb325f9d23⟩

def count (p : Fin 8) (m : Nat) : Fin 8 := ⟨(p.val+m)%8,by omega⟩

theorem next (p : Fin 8) (m : Nat) : count p (m+1)=count p m+1 := by
  apply Fin.ext
  change (p.val+(m+1))%8=((p.val+m)%8+1)%8
  omega

theorem checkStep (p : Fin 8) :
    showsBlock (cycle (shape p)) (shape (p+1))=true := by decide +revert +kernel

theorem counter {x : Row} {q : Bool} {p : Fin 8} (h : valid x [] q)
    (g : Exact x (shape p)) (m : Nat) :
    Exact (Wake.view x m) (shape (count p m)) := by
  induction m with
  | zero =>
    rw [Wake.zero,show count p 0=p from Fin.ext (Nat.mod_eq_of_lt p.isLt)]
    exact g
  | succ m ih =>
    rw [next,←Wake.plus]
    exact shrink (one (endless h m) ih) (checkStep _)

abbrev Triple := Bool × Bool × Bool

def digits (p : Fin 8) : Triple := (p.val.testBit 0,p.val.testBit 1,p.val.testBit 2)

def sample (x : Row) (i : Int) : Triple := (x (i+1),x (i+16),x (i+111))

theorem visible {x : Row} {p : Fin 8} (g : Exact x (shape p)) :
    sample x 0=digits p := by
  have v : ∀ i : Fin 8,110<(shape i).width ∧
      ((shape i).word.testBit 0,(shape i).word.testBit 15,(shape i).word.testBit 110)=digits i :=
    by decide +kernel
  obtain ⟨l,b⟩ := v p
  rw [←b]
  exact Prod.ext (g 0 (by omega)) (Prod.ext (g 15 (by omega)) (g 110 l))

theorem update (p : Fin 8) :
    let (q,s,r) := digits p
    digits (p+1)=(!q,s ^^ q,r ^^ (q && s)) := by decide +revert +kernel

def acts (x : Row) (t : Nat) (i : Int) :=
  let (q,s,r) := sample (ray x t) i
  sample (ray x (t+5)) (i+2)=(!q,s ^^ q,r ^^ (q && s))

theorem repeated {x : Row} {q : Bool} {p : Fin 8} (h : valid x [] q)
    (g : Exact x (shape p)) (m : Nat) :
    sample (ray x (5*m)) (2*↑m)=digits (count p m) ∧ acts x (5*m) (2*↑m) := by
  have a (k : Nat) : sample (ray x (5*k)) (2*↑k)=digits (count p k) := by
    have u := visible (counter h g k)
    simpa only [sample,Wake.view,shift,Int.zero_add] using u
  refine ⟨a m,?_⟩
  rw [acts,a,show (2:Int)*↑m+2=2*↑(m+1:Nat) by omega,←Nat.mul_succ,a,next]
  exact update _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
