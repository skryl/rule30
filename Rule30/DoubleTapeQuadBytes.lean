import Rule30.DoubleTapeQuadCausal
import Rule30.DoubleTapeThreeTandemBytes

/-!
Little-endian byte encoder. Both bank lengths and the report date
come from input sizes alone. The first return affecting Y is read
from the live four-state station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Bytes
open Two.Feedback
open Five.PairLatch (value)
abbrev digits := Three.Tandem.Bytes.digits
abbrev count := Three.Tandem.Bytes.count
abbrev source := Three.Tandem.Bytes.source
set_option Elab.async false

def bank (x : Nat) : Bank where
  bytes i := ⟨digits (x/2^(8*i)) 8,Three.Tandem.Bytes.length _ _⟩
  more := x.log2/8

def pair (x y : Nat) : Job := ⟨bank x,bank y⟩

theorem written (x i : Nat) : (bank x).lower i=digits x (8*i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Bank.lower,ih,Nat.mul_succ,digits,Three.Tandem.Bytes.split];rfl

theorem amount (x : Nat) : (bank x).amount=x := by
  rw [Bank.amount,Bank.bits,written, digits]
  exact Three.Tandem.Bytes.fit _ _ (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by simp only [Bank.n,bank];omega)))

theorem date (x y : Nat) : (pair x y).date=9170*(count x+count y)+6660 := rfl

theorem report_time (u : Job) (f : Job.Test) :
    Report.time (u.monitor f) (u.n+1)=u.date := by
  have e (i : Nat) (h : i≤u.n) : Stream.clock (u.monitor f) i=9170*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Stream.clock,ih (by omega),Job.monitor,if_pos (by omega),Job.period,Nat.mul_succ]
  rw [Report.time,Stream.clock,e _ (by omega),Job.monitor,if_neg (by omega),table_period,
    Job.date,Nat.add_assoc]

theorem values (x y : Nat) (f : Job.Test) :
    let u := pair x y
    let c := u.channel f
    let a := u.word f 3
    let b := run a (9170*count x)
    let d := run a (9170*(count x+count y))
    let req := Quad.read b
    req.val=min x 3 ∧ (Quad.read d).val=3-(req.val-y) ∧
    (value (u.x.word .initial (c.rows a) Five.Triple.Kind.third)+3)%(2^(8*count x))=x ∧
    (value (u.y.word .relay (c.rows b) Five.Triple.Kind.third)+req.val)%(2^(8*count y))=y := by
  obtain ⟨h,g,_,_,a,b⟩ := ((pair x y).completed f 3).1.values
  simp only [Job.when,pair,amount,Bank.modulus,Bank.bits,Bank.length,Job.n,Channel.time,
    show (Job.channel (pair x y) f).span=9170 by rfl,show (bank x).n=count x by rfl,
    show (bank y).n=count y by rfl] at h g a b
  exact ⟨h,g,a,b⟩

def decode (w : List Bool) := pair (w.count false) (w.count true)

theorem decoded (x y : Nat) : decode (source x y)=pair x y := by
  simp [decode,source,Three.Tandem.Bytes.source,List.count_replicate]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic.Bytes
