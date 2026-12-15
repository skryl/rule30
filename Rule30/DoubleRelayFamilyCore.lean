import Rule30.DoubleRelayFamilySource

/-!
Below the first gate, a choice of two low 64-bit words distinguishes
the case of a later C-zero event. The same four stationary wires hold
the residual amount under both independently forced gate outputs.
-/
namespace Rule30.Double.Relay.Family
open Rotor.Front.Pair.Compass
open Switch (Strip)

def large := (head true <<< 128) ||| 0x4c3e6a65edf35df09e093293d9cbc913

def word : Nat → Nat
  | 0 => input false
  | 1 => input true
  | _+2 => large

variable (m : Nat)

theorem top : word m >>> 128=head (bit m) := by
  match m with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | k+2 => exact (show large >>> 128=head true by decide +kernel)

def localTag (t : Nat) : Nat :=
  if t=0 ∨ t=64 then (if m=0 then 3 else 1)
  else if t=128 ∧ m≤1 then 2 else 0

def value (z : Int) := if z%64=0 then (source m (z/64)).tag else 0

theorem aligned (i : Int) : value m (64*i)=(source m i).tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

private theorem local_eq (t : Nat) (ht : t≤128) : localTag m t=value m ↑t := by
  by_cases a : t=0 ∨ t=64 ∨ t=128
  · rcases a with rfl|rfl|rfl
    · rw [show (↑(0:Nat):Int)=64*0 by decide,aligned,at_station m 0 (by decide)]
      cases m <;> rfl
    · rw [show (↑(64:Nat):Int)=64*1 by decide,aligned,at_station m 1 (by decide)]
      cases m <;> rfl
    rw [show (↑(128:Nat):Int)=64*2 by decide,aligned,source,at_two]
    simp [localTag,State.tag,State.shift,exitState,extra]
    split <;> split <;> omega
  rw [localTag,if_neg (by omega),if_neg (by omega),value,if_neg (by omega)]

private def Schedule (w first last : Nat) :=
  ∀ i : Fin 129, Guard.Match (power i.val w >>> (128-i.val))
    (if i.val=0 ∨ i.val=64 then first else if i.val=128 then last else 0)

set_option maxRecDepth 4000

private theorem checks : Schedule (input false) 3 2 ∧ Schedule (input true) 1 2 ∧
    Schedule large 1 0 := by
  unfold Schedule Guard.Match
  decide +kernel

private theorem covers (t : Nat) (ht : t≤128) :
    Guard.Match (power t (word m) >>> (128-t)) (localTag m t) := by
  match m with
  | 0 => simpa [localTag,word] using checks.1 ⟨t,by omega⟩
  | 1 => simpa [localTag,word] using checks.2.1 ⟨t,by omega⟩
  | k+2 =>
    simpa [localTag,word] using checks.2.2 ⟨t,by omega⟩

variable {m : Nat} {x : Row}

theorem local_report (h : Strip x (-128) (word m)) (t : Nat) (ht : t≤128) :
    Report (run x t) (value m ↑t) := by
  have g := drop (strip_after h t) (128-t)
  rw [show -128+(t:Int)+↑(128-t:Nat)=0 by omega] at g
  rw [← local_eq m t ht]
  exact report_word g (covers m t ht)

private def read (w : Nat) : Int :=
  if w.testBit 10 then (if w.testBit 26 ^^ w.testBit 32 then -1 else 1) *
    (if w.testBit 18 then 1 else 2) else 0

private def level (w : Nat) := w.testBit 8 ^^ (w.testBit 9 || w.testBit 10)

private theorem taps {w : Nat} (h : Strip x 0 w) :
    amount x=read w ∧ run x 1 9=level w ∧ x 18=w.testBit 18 := by
  have b : x 8=w.testBit 8 := h 8
  have c : x 9=w.testBit 9 := h 9
  have d : x 10=w.testBit 10 := h 10
  have e : x 18=w.testBit 18 := h 18
  have f : x 26=w.testBit 26 := h 26
  have g : x 32=w.testBit 32 := h 32
  refine ⟨?_,?_,e⟩
  · rw [amount,read,d,e,f,g]
  change (x 8 ^^ (x 9 || x 10))=_
  rw [level,b,c,d]

private def Correct (w : Nat) (a r s : Bool) :=
  let x := w >>> 128
  let y := advance 128 w r >>> 64
  let z := advance 64 (advance 128 w r) s
  read x=2*(a.toNat:Int) ∧ read y=read x-r.toNat ∧ read z=read y-s.toNat ∧
  level x=a ∧ level y=decide (read y≠0) ∧
  x.testBit 18=false ∧ y.testBit 18=r ∧ z.testBit 18=(r ^^ s)

private theorem arithmetic : ∀ r s : Bool,
    Correct (input false) false r s ∧ Correct (input true) true r s ∧
    Correct large true r s := by
  unfold Correct
  decide +kernel

private theorem valid (m : Nat) (r s : Bool) : Correct (word m) (bit m) r s := by
  match m with
  | 0 => exact (arithmetic r s).1
  | 1 => exact (arithmetic r s).2.1
  | _+2 => exact (arithmetic r s).2.2

/-- The live low amount combines with a constant high part for all
three commands. No simulated input is injected after the launch. -/
def amountAt (m : Nat) (x : Row) := extra m+amount x

theorem control (h : Strip x (-128) (word m)) (r s : Bool) :
    let y := turn x r
    let z := turn y s
    amountAt m x=2*(m:Int) ∧ amountAt m y=amountAt m x-r.toNat ∧
    amountAt m z=amountAt m y-s.toNat ∧ run x 1 9=bit m ∧
    run y 1 9=decide (amountAt m y≠0) ∧
    x 18=false ∧ y 18=r ∧ z 18=(r ^^ s) := by
  have u : Strip (turn x r) (-64) (advance 128 (word m) r) := moved (m:=128) h r
  have v : Strip (turn (turn x r) s) 0 (advance 64 (advance 128 (word m) r) s) :=
    moved (m:=64) u s
  have h₀ : Strip x 0 (word m >>> 128) := drop h 128
  have h₁ : Strip (turn x r) 0 (advance 128 (word m) r >>> 64) := drop u 64
  obtain ⟨a,b,c⟩ := taps h₀
  obtain ⟨d,e,f⟩ := taps h₁
  obtain ⟨g,_,k⟩ := taps v
  have q := valid m r s
  dsimp only [Correct] at q
  rw [← a,← d,← g,← b,← e,← c,← f,← k] at q
  dsimp only [amountAt]
  refine ⟨?_,by omega,by omega,q.2.2.2.1,?_,q.2.2.2.2.2⟩
  · have n := q.1
    cases m <;> simp [extra,bit] at n ⊢ <;> omega
  rw [q.2.2.2.2.1]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  have l := q.1
  have n := q.2.1
  cases m <;> cases r <;> simp [extra,bit] at l n ⊢ <;> omega

end Rule30.Double.Relay.Family
