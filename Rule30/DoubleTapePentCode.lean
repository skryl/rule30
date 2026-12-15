import Rule30.DoubleTapePentTransfer
import Rule30.DoubleTapeThreeTandemBytes

/-!
A direct translator from two natural numbers. The west exterior
is common to all operand lengths and values, the east is blank,
and the work strip has length linear in the total bit length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Code
open Two.Feedback
set_option Elab.async false

abbrev source := Three.Tandem.Bytes.source
def count (x : Nat) := x.log2/2+1
def limb (v : Nat) : Limb := ⟨decide (v%2=1),decide ((v/2)%2=1)⟩
def bank (x : Nat) : Bank := ⟨fun i => limb (x/2^(2*i)),x.log2/2⟩
def pair (x y : Nat) : Job := ⟨bank x,bank y⟩
def decode (w : List Bool) := pair (w.count false) (w.count true)
def code (f : Train.Test) (q : State) :=
  Report.encoder (fun w => (decode w).train.monitor 2 f) (fun w =>
    (decode w).train.offset 2+1) (fun _ => q)

theorem lower (x i : Nat) : (bank x).lower i=Three.Tandem.Bytes.digits x (2*i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Bank.lower,ih,Nat.mul_succ,Three.Tandem.Bytes.split];rfl

theorem amount (x : Nat) : (bank x).amount=x := by
  rw [Bank.amount,Bank.bits,lower]
  exact Three.Tandem.Bytes.fit _ _ (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by simp only [Bank.n,bank];omega)))

theorem decoded (x y : Nat) : decode (source x y)=pair x y := by
  simp [decode,source,Three.Tandem.Bytes.source,List.count_replicate]

theorem date (x y : Nat) : (pair x y).date=8756*(count x+count y)+13132 := by
  rw [Nat.mul_add]
  rfl

theorem physical (x y : Nat) (f : Train.Test) (q : State) :
    (code f q).row (source x y)=(pair x y).input f q := by
  rw [code,Report.physical,decoded]
  rfl

theorem pin (x y : Nat) (f : Train.Test) (j : Int) :
    (code f 0).row (source x y) j≠(code f 4).row (source x y) j ↔ j= -2 := by
  rw [physical,physical,Job.pin]

theorem size (x y : Nat) (f : Train.Test) (q : State) :
    ((code f q).data (source x y)).length=
      Report.size (8756*(count x+count y)+22828) := by
  simp only [code,Report.encoder,Seal.encode,List.length_ofFn,decoded]
  rw [Report.erase,Train.time,Job.when,date,Nat.add_assoc]
  rfl

theorem exact_time (x y t : Nat) :
    Report.alarm.fires (run ((code Job.accept 4).row (source x y)) t) ↔
      t=8756*(count x+count y)+13132 ∧ min x 4≤y := by
  rw [physical,Job.exact,date]
  simp only [pair,amount]

theorem data (x y : Nat) (f : Train.Test) :
    let a := (code f 4).row (source x y)
    let b := run a (8756*count x)
    let r := Pent.read b
    r.val=min x 4 ∧ (Pent.read (run b (8756*count y))=4 ↔ r.val≤y) ∧
    (bank x).word a Five.Fourth.source=(bank x).bits ∧
    (bank y).word b Five.Fourth.source=(bank y).bits ∧
    (value ((bank x).word a (Limb.write 3))+4)%(2^(2*count x))=x ∧
    (value ((bank y).word b (Limb.write 3))+r.val)%(2^(2*count y))=y := by
  rw [physical]
  have e := (pair x y).values f
  simp only [pair,amount,Bank.time,Bank.modulus,Bank.bits,Bank.length,
    show (bank x).n=count x by rfl,show (bank y).n=count y by rfl] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic.Code
