import Rule30.TransitReturnCatalog

/-!
Check all possible one-cell extensions of the catalog. The predicted
new low signal includes the final bit, so the checker can test the
one-step recurrence and whether the new low bit has returned.
-/
namespace Rule30.Transit.ReturnTrace.Catalog
open Plan.Packed (ones)

def prediction (i : Nat) (d : Bool) :=
  let u := b i <<< 1
  let v := u ^^^ (u <<< 1)
  let w := v ^^^ (v <<< 2)
  let x := w ^^^ (w <<< 4)
  let y := x ^^^ (x <<< 8)
  let z := y ^^^ (y <<< 16)
  let q := z ^^^ (z <<< 32)
  (q ^^^ (if d then ones 64 else 0)) &&& ones (ticks i+1)

def valid (i : Nat) (d : Bool) :=
  let s := prediction i d
  let t := ticks i
  let j := child i d
  decide (s.testBit 0=d ∧
    (s >>> 1)=((s ^^^ b i) &&& ones t) ∧
    (s.testBit t=d → j<count ∧ ticks j=t ∧
      a j=(s &&& ones t) ∧ b j=((s ||| a i) &&& ones t)))

def check : Nat → Nat → Bool
  | 0, i => if i<count then valid i false && valid i true else true
  | k+1, i => check k (i*2) && check k (i*2+1)

set_option maxHeartbeats 20000000
set_option maxRecDepth 4000

theorem roots : ∀ i : Fin 64, ticks i.val=i.val ∧ a i.val=0 ∧ b i.val=0 := by
  decide +kernel

set_option Elab.async false

private theorem chunk0 : check 8 0=true := by decide +kernel
private theorem chunk1 : check 8 1=true := by decide +kernel
private theorem chunk2 : check 8 2=true := by decide +kernel
private theorem chunk3 : check 8 3=true := by decide +kernel
private theorem chunk4 : check 8 4=true := by decide +kernel
private theorem chunk5 : check 8 5=true := by decide +kernel
private theorem chunk6 : check 8 6=true := by decide +kernel
private theorem chunk7 : check 8 7=true := by decide +kernel
private theorem chunk8 : check 8 8=true := by decide +kernel
private theorem chunk9 : check 8 9=true := by decide +kernel
private theorem chunk10 : check 8 10=true := by decide +kernel
private theorem chunk11 : check 8 11=true := by decide +kernel
private theorem chunk12 : check 8 12=true := by decide +kernel
private theorem chunk13 : check 8 13=true := by decide +kernel
private theorem chunk14 : check 8 14=true := by decide +kernel
private theorem chunk15 : check 8 15=true := by decide +kernel

private theorem pair {k i : Nat} (l : check k (i*2)=true) (r : check k (i*2+1)=true) :
    check (k+1) i = true := by rw [check,l,r];rfl

theorem verified : check 12 0=true := by
  apply pair <;> apply pair <;> apply pair <;> apply pair
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15

end Rule30.Transit.ReturnTrace.Catalog
