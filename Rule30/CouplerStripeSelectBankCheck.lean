import Rule30.CouplerStripeSelectBankLocal

/-! Pair the receiver with itself half a period later.
Each row of the finite certificate allows all destinations after
a positive even number of steps avoiding the specified write.
Both successors and the exclusion of an exchanged pair are checked. -/
namespace Rule30.WriteChain.Select.Bank
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 24000000
abbrev Frame := Pair × Pair

def code (v : Frame) : Nat :=
  8*v.1.1.toNat+4*v.1.2.toNat+2*v.2.1.toNat+v.2.2.toNat

def turn (v : Frame) (b : Bool) : Frame :=
  (step v.1 b,step v.2 (!b))

def want (n : Fin 3) : Pair := (decide (n.val=2),decide (n.val≠0))

def matchOne (n : Fin 3) (v : Pair) (b : Bool) :=
  (b == (want n).1) && (!v.1) && (v.2 == (want n).2)

def miss (n : Fin 3) (v : Frame) (b : Bool) :=
  !(matchOne n v.1 b || matchOne n v.2 (!b))

def table (n : Fin 3) : Nat :=
  if n.val=0 then
    0x104010401040100010401040104010001040104010401000004000400040000
  else if n.val=1 then
    0x21a421a40120012021a421a401200120002400240000002c002400241120112c
  else
    0x124012400240120012401240024012001200120000001200024002400240136

def allowed (n : Fin 3) (a v : Frame) : Bool :=
  (table n).testBit (16*code a + code v)

theorem checked (n : Fin 3) (a v : Frame) (b c : Bool) :
    (a=v ∨ allowed n a v=true) → miss n v b=true → miss n (turn v b) c=true →
    allowed n a (turn (turn v b) c)=true := by
  rcases a with ⟨⟨e,f⟩,g,h⟩
  rcases v with ⟨⟨i,j⟩,k,l⟩
  decide +revert +kernel

theorem noSwap (n : Fin 3) (a : Frame) :
    allowed n a (a.2,a.1)=false := by
  rcases a with ⟨⟨e,f⟩,g,h⟩
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank
