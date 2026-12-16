import Rule30.TagRelayApexTagLatchTrace
import Rule30.TagRelayApexTagRead

/-! Read the branch before and after an append on the fifteen
fixed taps of the Apex tag register, including its stationary beacon. -/
namespace Rule30.TagRelay.Apex.Tag.Latch
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Screen (value time site decode)
open Recurrent (toggle)

variable {x : Row} {b : Bool}

theorem input_bit (g : Prepared x (label b)) (m : Nat) :
    run x (52140*m+36027) (-619)=b ∧ run x (date m) 168=(!b) := by
  have a := Screen.head (cycles g m) 2
  have p : ∀c : Bool,(reaches (label c) 2).head?.getD false=c := by decide +kernel
  rw [p,show visit*2+1267=36027 by decide,←run_add] at a
  exact ⟨a,(switch g m).1⟩

/-- The next occupancy and data taps read the entire printed word
if the generated site is low and read the empty tape if it is high.
This holds for both natural and forced values. -/
theorem slots (g : Prepared x (label b)) (m : Nat) (v a : Bool) (j : Fin 7) :
    decode a j (run (force (run x (date m)) v) (388+time a j) (site a j))=
      value (if v then [] else bits "011") a j := by
  have h := Screen.read (selects g m v) 0 a j
  rw [Nat.mul_zero,Nat.zero_add,←run_add] at h
  have p : ∀c : Bool,reaches (label (!c)) 0=(if c then [] else bits "011") :=
    by decide +kernel
  rwa [p] at h

/-- For input 11011 the old four slots survive. Only the three
new slots lose their occupancy flags after the edit at site 177. -/
theorem selective_slots (g : Prepared x 10) (m : Nat) (a : Bool) (j : Fin 7) :
    decode a j (run x (next m+time a j) (site a j))=
      value (bits "1011011") a j ∧
    decode a j (run (toggle (run x (date m)) 177) (388+time a j) (site a j))=
      value (bits "1011") a j := by
  have h := Select.switch g m
  have u := Screen.read h.2.1 0 a j
  have w := Screen.read h.2.2 0 a j
  rw [Nat.mul_zero,Nat.zero_add,←run_add] at u w
  exact ⟨u,w⟩

theorem physical : ∃e : Encoding,∀b : Bool,
    let z := e.row (tape (label b))
    Prepared z (label b) ∧
    (∀m,Prepared (resume z m) (label (!b))) ∧
    (∀m n,Prepared (resume (resume z m) n) (label b)) ∧
    (∀m t,trial z m t sensor≠run z t sensor ↔ ∃n,t=next m+17380*n+2115) ∧
    (∀dense m t,test dense (trial z m) t ↔
      if t<next m then b=false ∧ ∃n,t=17380*n+2109
      else b=true ∧ ∃n,t=next m+17380*n+2109) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun b => ?_⟩
  have a := h (label b)
  exact ⟨a,fun m => (switch a m).2,rearm a,difference a,detected a⟩

end Rule30.TagRelay.Apex.Tag.Latch
