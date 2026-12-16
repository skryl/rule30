import Rule30.HiddenTileHollyToggleKeys

/-! Three independently programmed serial rewrites in one Holly return.
A four-bit setting changes the head on the four words whose middle bit
is the selected constant. The paired settings therefore implement any
fixed Boolean function of the current three bits. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Three
open Hub (first second third shift)
open Toggle (Op index group routeIn)

abbrev Nibble := Fin 16

def four (a b c d : Bool) : Nibble :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat,by
    have lim (x : Bool) : x.toNat≤1 := by cases x <;> decide
    have := lim a
    have := lim b
    have := lim c
    have := lim d
    omega⟩

def setting (o : Op) (m : Bool) :=
  if m then four (o 6) (o 7) (o 2) (o 3) else four (o 4) (o 5) (o 0) (o 1)

def read (k : Nibble) (i : Value) : Bool :=
  k.val.testBit (2*(first i).toNat+(third i).toNat)

def switch (m : Bool) (k : Nibble) (i : Value) : Value :=
  if second i=m then index (group i) (read k i) else i

def input (i : Value) : Phase := entry (Toggle.pair (group i) (first i))

def output (i : Value) : Phase := entry [5,0,3,2,6,4,1,7][i.val]!

def depart (k : Nibble) : Code := decode 92 [
  0x4d0c24c65465ba27e5c42b503,
  0x88f924eed52fbe352f8db12a,
  0xdb6794b8c6558de84fe10695cd6,
  0x3019af9bf23ab0fbc36418,
  0x2b56d4af8f79374723286671a0,
  0x1b0e72c08e067055c8eb5ec,
  0x1b0e72cb72d99cf04759bee,
  0xdb6794b8c6558de838220a6f7c2,
  0x2b56d4af8f79346e6221b038c9,
  0x2b56d4bad24fcec4b0fee6a20c,
  0x4d0c24c65465b270a8e904ae0,
  0x1860d7a2c0b42ca0e24399cd85f,
  0x301f885a792af8133b907f,
  0x1860d7a2c0b42c3e5682598c170,
  0x2b56d4af8f8bff7a049ee8c807,
  0x4d0c24c65465aea08a0afbda2][k.val]!

def continueCode (k : Nibble) : Code := decode 83 [
  0x904d0eada00e739a40edf0,
  0x904d0eada5ef632475faff,
  0x2da861a4f05ce3b23d2c9268,
  0x1c83441e88a2ca099985a,
  0x10088fda67b047152b8b0d,
  0x19aeb6ecc6cffa3b4d32b2473,
  0x10088fe0db83742ce1305c,
  0x904d0eada02192b04624f6,
  0x82047e0eae6b9add13971975db,
  0x1c83fa96ad1560335a20a,
  0x512b5841aa081ada703db3b,
  0x904d0eada046a69b0dac23,
  0x32ac71640db5ffab7d08,
  0x82047e0eae6b96a325d6879fe7,
  0x512b5841aa6daafee4682ff,
  0x512b5841aa12987d37a33a2][k.val]!

def finish (k : Nibble) : Code := decode 97 [
  0x7525de386865ce34ecf2ac6d84d76f,
  0x7525de386865ce391be7beb6d5988e,
  0x1723ecaf7ceb05f7a4fa797f3242b,
  0x82047e0eaf188d6e665390f2a0,
  0xe7246e52fd34b51ebf582f2bf,
  0x1723ecaf7ceb05f77ddd76a066762,
  0x512b586284007387f0444d0,
  0x29236be2a5300a9b8a6d4b99c5ad,
  0x7525de386865ce34ecf2ac3ffc8487,
  0x2da861b76a1a46fafa45594e,
  0x7525de386865ce34ecf2ac400c8927,
  0xe7246e52fd3247c7f805681ef,
  0x29236be2a5657fd26071c3c3c6d2,
  0x41e54cffbab943fdc5488147971adc8,
  0x1723ecaf7ceb05f7e73f3ee8e8407,
  0x492286e8421c84a2bd2f5314dc8][k.val]!

def startCode (o : Op) := depart (setting o false) ++ finish (setting o true)
def nextCode (o : Op) := continueCode (setting o false) ++ finish (setting o true)

set_option maxRecDepth 12000
set_option maxHeartbeats 50000000

theorem depart_cost (k : Nibble) : cost (depart k)=92 := by decide +revert +kernel
theorem continueCode_cost (k : Nibble) : cost (continueCode k)=83 := by decide +revert +kernel
theorem finish_cost (k : Nibble) : cost (finish k)=97 := by decide +revert +kernel

theorem depart_act (k : Nibble) (i : Value) :
    apply (depart k) (entry (arrive (label i)))=input (switch false k i) := by
  decide +revert +kernel

theorem continueCode_act (k : Nibble) (i : Value) :
    apply (continueCode k) (output i)=input (switch false k i) := by
  decide +revert +kernel

theorem finish_act (k : Nibble) (i : Value) :
    apply (finish k) (input i)=input (switch true k i) := by
  decide +revert +kernel

theorem target_eq (o : Op) (i : Value) (v : Bool) :
    entry (Toggle.target (routeIn o i) v)=output (shift i v) :=
  (by decide : ∀j : Value, ∀b v : Bool,
    entry (Toggle.target (Toggle.pair (group j) b) v)=output (shift j v)) i (o i) v

theorem selected (o : Op) (i : Value) : read (setting o (second i)) i=o i := by
  have h (a b c d : Bool) :
      (four a b c d).val.testBit 0=a ∧ (four a b c d).val.testBit 1=b ∧
      (four a b c d).val.testBit 2=c ∧ (four a b c d).val.testBit 3=d := by
    decide +revert +kernel
  have l := h (o 4) (o 5) (o 0) (o 1)
  have u := h (o 6) (o 7) (o 2) (o 3)
  have d : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 :=
    (by decide : ∀j : Value,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) i
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact l.2.2.1
  · exact l.2.2.2
  · exact u.2.2.1
  · exact u.2.2.2
  · exact l.1
  · exact l.2.1
  · exact u.1
  · exact u.2.1

theorem switches (o : Op) (i : Value) :
    input (switch true (setting o true) (switch false (setting o false) i))=entry (routeIn o i) := by
  have z (j : Value) (v : Bool) :
      input (index (group j) v)=entry (Toggle.pair (group j) v) ∧
      second (index (group j) v)=second j := by decide +revert +kernel
  have h := selected o i
  cases e : second i
  · rw [e] at h
    simp only [switch,e,if_true,h,(z i (o i)).2]
    exact (z i (o i)).1
  · rw [e] at h
    simp only [switch,e,Bool.true_eq_false,if_false,if_true,h]
    exact (z i (o i)).1

theorem start_cost (o : Op) : cost (startCode o)=189 := by
  rw [startCode,cost.add,depart_cost,finish_cost]

theorem next_cost (o : Op) : cost (nextCode o)=180 := by
  rw [nextCode,cost.add,continueCode_cost,finish_cost]

theorem start_act (o : Op) (i : Value) :
    apply (startCode o) (entry (arrive (label i)))=entry (routeIn o i) := by
  rw [startCode,apply.add,depart_act,finish_act,switches]

theorem next_act (o : Op) (i : Value) :
    apply (nextCode o) (output i)=entry (routeIn o i) := by
  rw [nextCode,apply.add,continueCode_act,finish_act,switches]

end Rule30.HiddenTile.Holly.Home.Radix.Three
