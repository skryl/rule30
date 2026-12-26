import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPack
import Rule30.SuccinctCode

/-! A bit count for the two-pin seed with fixed zero
backgrounds. Store the blank gap length once for the
negative origin and again in the canonical word. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxHeartbeats 900000
open Succinct (Word readNumber)

def wire (x : Row) (j : Nat) (o : Int) (b d : Bool) :=
  Succinct.number (-1-o).toNat ++ (pairSeed x j o b d).body.code

def decode (w : List Bool) : Option Succinct.Seed := do
  let (n,left) := readNumber w
  let body ← Word.decode left
  return ⟨-2-↑n,body⟩

theorem restore (x : Row) (j : Nat) {o : Int} (l : o<0) (b d : Bool) :
    decode (wire x j o b d)=some (pairSeed x j o b d) := by
  simp only [wire,decode,Succinct.number_ok,Word.roundtrip]
  rw [show (-2:Int)-↑(-1-o).toNat=o-1 by omega]
  rfl

theorem cost (x : Row) (j : Nat) (o : Int) (b d : Bool) :
    (wire x j o b d).length=j+33+2*(j+1).log2+4*(-1-o).toNat.log2 := by
  simp only [wire,List.length_append,pairSeed,Word.code,Word.zeros,literalRow,
    List.length_cons,List.length_nil,List.length_ofFn,Succinct.number_length]
  rw [show (0+1+1:Nat).log2=1 from Nat.log2_two_pow (n:=1),show (0+1:Nat).log2=0 from Nat.log2_two_pow (n:=0)]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
