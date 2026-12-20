import Rule30.LampStopQuintWakeActFullData

/-!
Full adder. Three independent literal inputs yield carry and sum at
the ordinary low and high ports of the same recurrent wake, respectively.
The first input also survives as the retained bit.
-/
namespace Rule30.LampStop.Quint.Wake.Act.Adder
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

def data (b c d : Bool) :=
  (Full.data 5 b c ^^^ 0x208000001c00000) ||| (d.toNat <<< 30)
def out (b c d : Bool) : Index :=
  ⟨((b && c) || (b && d) || (c && d)).toNat+2*(b ^^ c ^^ d).toNat,by
    cases b <;> cases c <;> cases d <;> decide⟩

theorem low (b c d : Bool) :
    lo (out b c d)=((b && c) || (b && d) || (c && d)) := by
  revert b c d
  decide +kernel

theorem high (b c d : Bool) : hi (out b c d)=(b ^^ c ^^ d) := by
  revert b c d
  decide +kernel

theorem add (b c d : Bool) :
    b.toNat + c.toNat + d.toNat =
      2 * (lo (out b c d)).toNat + (hi (out b c d)).toNat := by
  revert b c d
  decide +kernel

theorem pins (b c d : Bool) :
    (data b c d).testBit 9=b ∧ (data b c d).testBit 20=c ∧ (data b c d).testBit 30=d := by
  revert b c d
  decide +kernel

theorem rest (b c d : Bool) (n : Nat) (a : n≠9) (l : n≠20) (r : n≠30) :
    (data b c d).testBit n=(data false false false).testBit n := by
  rw [data,data,Nat.testBit_or,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_xor,Full.rest _ _ _ _ a l]
  cases d
  · rfl
  change (_ || ((1:Nat) <<< 30).testBit n)=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_false (Ne.symm r)]
  simp

def load (m : Nat) (b c d : Bool) : Row := fun r =>
  if 60*↑m≤r ∧ r<60*↑m+1100 then
    (data b c d).testBit (r-60*↑m).toNat
  else stock 0 r

theorem installed (m : Nat) (b c d : Bool) :
    Patch (load m b c d) (60*m) 1100 (data b c d) := by
  constructor
  · intro k i l
    rw [load,if_neg (by omega),←stock_shift m]
    unfold stock
    congr 1;omega
  intro k l
  rw [load,if_pos (by omega),show (60*↑m+↑k-60*↑m:Int).toNat=k by omega]

theorem literals (m : Nat) (b c d : Bool) :
    let x := load m b c d
    x (60*m+9)=b ∧ x (60*m+20)=c ∧ x (60*m+30)=d ∧
    ∀r, r≠60*m+9 → r≠60*m+20 → r≠60*m+30 → x r=load m false false false r := by
  have a := installed m b c d
  refine ⟨(a.2 9 (by decide)).trans (pins b c d).1,
    (a.2 20 (by decide)).trans (pins b c d).2.1,
    (a.2 30 (by decide)).trans (pins b c d).2.2,?_⟩
  intro r l q v
  unfold load
  split
  · rw [rest _ _ _ _ (by omega) (by omega) (by omega)]
  rfl

def valid (b c d : Bool) :=
  travel (size b (out b c d)) (word b (out b c d)) 76 1100 (data b c d)

private theorem ok000 : valid false false false=true := by decide +kernel
private theorem ok001 : valid false false true=true := by decide +kernel
private theorem ok010 : valid false true false=true := by decide +kernel
private theorem ok011 : valid false true true=true := by decide +kernel
private theorem ok100 : valid true false false=true := by decide +kernel
private theorem ok101 : valid true false true=true := by decide +kernel
private theorem ok110 : valid true true false=true := by decide +kernel
private theorem ok111 : valid true true true=true := by decide +kernel

theorem table (b c d : Bool) : valid b c d=true := by
  cases b <;> cases c <;> cases d
  · exact ok000
  · exact ok001
  · exact ok010
  · exact ok011
  · exact ok100
  · exact ok101
  · exact ok110
  exact ok111

theorem fire {x : Row} {j : Int} {b c d : Bool} (h : Patch x j 1100 (data b c d)) :
    Live (run x 6840) (j-2280) b (out b c d) := by
  have u := h.travel (table b c d)
  rw [show 90*76=6840 by rfl,show (30:Int)*↑(76:Nat)=2280 by rfl] at u
  exact u

end Rule30.LampStop.Quint.Wake.Act.Adder
