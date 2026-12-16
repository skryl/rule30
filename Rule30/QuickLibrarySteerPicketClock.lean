import Rule30.QuickLibrarySteerCone

namespace Rule30.Quick.Seven.Library.Steer.Picket
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A four-tick clock on the fixed spatial background 1011111.
All sites from 2 eastward are free at installation. -/

def stock : Row := fun i => decide (i%7≠1)
def Prefix (x : Row) (j : Int) := ∀i<j,x i=stock i
def Head (x : Row) := Prefix x 2
def beat (t : Nat) := (0x9:Nat).testBit (t%4)

variable {x : Row} {j : Int}

theorem space (t : Nat) (a b : Int) (e : a%7=b%7) :
    run stock t a=run stock t b := by
  induction t generalizing a b with
  | zero => simp [run,stock,e]
  | succ t ih =>
    rw [run,Rule30.step,Rule30.step,ih (a-1) (b-1) (by omega),ih a b e,ih (a+1) (b+1) (by omega)]

theorem cycle : run stock 4=stock := by
  have p : ∀k : Fin 7, run stock 4 k.val=stock k.val := by decide +kernel
  funext i
  let k : Fin 7 := ⟨(i%7).toNat,by omega⟩
  rw [space _ _ k.val (by unfold k;dsimp;omega),p]
  exact space 0 _ _ (by unfold k;dsimp;omega)

theorem Prefix.cone (h : Prefix x j) (t : Nat) (i : Int) (l : i+t<j) :
    run x t i=run stock t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem Prefix.read (h : Prefix x j) {i : Int} {m z : Nat} (q : i+m≤j)
    (a : ∀k : Fin m,z.testBit k.val=stock (i+k.val)) : Has x i m z := by
  intro k l
  rw [h _ (by omega)]
  exact a ⟨k,l⟩

theorem Head.next (h : Head x) (q : x 2=true) : Head (run x 4) := by
  have e : Prefix x 3 := by
    intro i l
    by_cases z : i=2
    · subst i;exact q
    exact h i (by omega)
  have f : Has x (-5) 8 0xbf := e.read (by decide) (by decide +kernel)
  have a := Cone.choices (t:=4) (m:=3) (s:=[3]) f (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at a
  intro i l
  by_cases u : i< -1
  · rw [e.cone _ _ (by omega),cycle]
  rcases (show i= -1 ∨ i=0 ∨ i=1 by omega) with rfl|rfl|rfl
  · exact (a 0 (by decide)).symm
  · exact (a 1 (by decide)).symm
  exact (a 2 (by decide)).symm

theorem Head.before (h : Head x) (t : Nat) (l : t<2) :
    run x t 0=beat t := by
  have d : Prefix x 2 := h
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
  · exact h 0 (by decide)
  exact d.cone 1 _ (by decide)

theorem Head.two (h : Head x) : run x 2 0= !x 2 := by
  have d : Prefix x 2 := h
  rw [run,Rule30.step,d.cone 1 (0-1) (by decide),d.cone 1 0 (by decide)]
  change localRule false false (localRule (x 0) (x 1) (x 2))= !x 2
  rw [h 0 (by decide),h 1 (by decide)]
  cases x 2 <;> rfl

theorem Head.frame (h : Head x) (q : x 2=true) (t : Nat) (l : t<4) :
    run x t 0=beat t := by
  by_cases a : t<2
  · exact h.before t a
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · rw [h.two,q];rfl
  have e : Prefix x 3 := by
    intro i l
    by_cases z : i=2
    · subst i;exact q
    exact h i (by omega)
  have f : Has x (-3) 6 0x2f := e.read (by decide) (by decide +kernel)
  have a := Cone.choices (t:=3) (m:=1) (s:=[1]) f (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at a
  exact (a 0 (by decide)).symm

theorem Head.data (h : Head x) {k z : Nat} (p : Has x 0 k z) :
    Has x (-4) (4+k) (join 1 4 15 z) := by
  have d : Prefix x 2 := h
  have f : Has x (-4) 4 15 := d.read (by decide) (by decide +kernel)
  exact f.append p

end Rule30.Quick.Seven.Library.Steer.Picket
