import Rule30.CyclicScanDuetGate
import Rule30.CyclicBankRewrite

/-! Intervene twice at the very same coordinate. The early edit changes
exactly one arriving pin. The later edit toggles its freshly stored answer. -/
namespace Rule30.CyclicScan.Duet
open Ruler
set_option Elab.async false

def change (x : Row) (i : Int) (b : Bool) := if b then CyclicBank.edit x i else x

theorem change.bit (x : Row) (i : Int) (b : Bool) : change x i b i=(x i ^^ b) := by
  cases b <;> simp [change,CyclicBank.edit]

theorem change.other (x : Row) (i : Int) (b : Bool) {j : Int} (l : j≠i) :
    change x i b j=x j := by cases b <;> simp [change,CyclicBank.edit,l]

theorem change.apply {x y : Row} {j : Int} {e : Bool} (h : Entry x j y e) (v : Bool) :
    Entry (change x j v) j y (e ^^ v) :=
  ⟨fun _ l => (other _ _ _ (by omega)).trans (h.1 _ l),
    (other _ _ _ (by omega)).trans h.2.1,by rw [bit,h.2.2]⟩

variable {x y : Row} {j : Int} {b e : Bool}

theorem Entry.switch (h : Entry x j (lay j b y) e) (v : Bool) :
    Entry (change x (j-9) v) j (lay j (b ^^ v) y) e := by
  have c : ∀ b v : Bool, ∀ i : Fin 15, i.val≠7 →
      (word b false 0).testBit i.val=(word (b ^^ v) false 0).testBit i.val := by decide +kernel
  refine ⟨?_,(change.other _ _ _ (by omega)).trans h.2.1,
    (change.other _ _ _ (by omega)).trans h.2.2⟩
  intro i l
  by_cases g : i=j-9
  · rw [g,change.bit,h.pin,lay,if_neg (by omega),show (j-9-(j-16)).toNat=7 by omega]
    exact (pins (b ^^ v) false 0).1.symm
  rw [change.other _ _ _ g,h.1 _ l,lay,lay]
  split
  · rfl
  exact c b v ⟨(i-(j-16)).toNat,by omega⟩ (by dsimp only;omega)

private theorem isolated : ∀ b v e : Bool, ∀ u : Fin 4, ∀ i : Fin 4,
    (Vote.evolve (word (b ^^ v) e u.val) 2).testBit (3+i.val)=
    (Vote.evolve (word b e u.val) 2).testBit (3+i.val) := by decide +kernel

/-- A first-write intervention recovers the alternative *entire row*. -/
theorem Entry.transfer (h : Entry x j (lay j b y) e) (v : Bool) :
    change (run x 2) (j-7) v=run (change x (j-9) v) 2 := by
  have g := h.switch v
  funext i
  by_cases f : i=j-7
  · have t : ∀ b e : Bool, (Duet.column b e).testBit 2=b := by decide
    rw [f,change.bit,h.column 2 (by decide),g.column 2 (by decide),t,t]
  rw [change.other _ _ _ f]
  by_cases a : i<j-11 ∨ j-7<i
  · apply light_cone
    intro k y z
    exact (change.other x (j-9) v (by omega)).symm
  let k := (i-(j-11)).toNat
  have l : k<4 := by unfold k;omega
  have z : i=j-16+↑(3+k:Nat)+↑(2:Nat) := by unfold k;omega
  have s : tail (change x (j-9) v) j=tail x j := by
    apply Fin.ext
    simp only [tail,change.other _ _ _ (show j+1≠j-9 by omega),
      change.other _ _ _ (show j+2≠j-9 by omega)]
  have d := h.trace 2 (3+k) (by omega)
  have c := g.trace 2 (3+k) (by omega)
  rw [s] at c
  unfold frame at c d
  rw [z,d,c]
  exact (isolated b v e (tail x j) ⟨k,l⟩).symm

def repeatAt (x : Row) (i : Int) (v w : Bool) :=
  change (run (change (run x 2) i v) 7) i w

theorem Entry.pair (h : Entry x j (lay j b y) e) (r : y (j-7-1)=false) (v w : Bool) :
    Entry (repeatAt x (j-7) v w) (j-7) y ((e ^^ (b ^^ v)) ^^ w) := by
  rw [repeatAt,h.transfer,←run_add]
  exact change.apply ((h.switch v).next r) w

end Rule30.CyclicScan.Duet
