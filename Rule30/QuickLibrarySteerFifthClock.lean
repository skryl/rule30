import Rule30.QuickLibrarySteerCone

namespace Rule30.Quick.Seven.Library.Steer.Fifth
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A period-five clock on the fixed spatial background 00111.
All sites from 2 eastward are free at installation. -/

def stock : Row := fun i => decide (2≤i%5)
def Prefix (x : Row) (j : Int) := ∀i<j,x i=stock i
def Head (x : Row) := Prefix x 2
def beat (t : Nat) := (0x16:Nat).testBit (t%5)

variable {x : Row} {j : Int}

theorem space (t : Nat) (a b : Int) (e : a%5=b%5) :
    run stock t a=run stock t b := by
  induction t generalizing a b with
  | zero => simp [run,stock,e]
  | succ t ih =>
    rw [run,Rule30.step,Rule30.step,ih (a-1) (b-1) (by omega),ih a b e,ih (a+1) (b+1) (by omega)]

theorem cycle : run stock 5=stock := by
  have p : ∀k : Fin 5, run stock 5 k.val=stock k.val := by decide +kernel
  funext i
  let k : Fin 5 := ⟨(i%5).toNat,by omega⟩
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

theorem Head.next (h : Head x) (q : x 2=true) : Head (run x 5) := by
  have e : Prefix x 3 := by
    intro i l
    by_cases z : i=2
    · subst i;exact q
    exact h i (by omega)
  have f : Has x (-7) 10 0x273 := e.read (by decide) (by decide +kernel)
  have a := Cone.choices (t:=5) (m:=4) (s:=[3]) f (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at a
  intro i l
  by_cases u : i< -2
  · rw [e.cone _ _ (by omega),cycle]
  rcases (show i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 by omega) with rfl|rfl|rfl|rfl
  · exact (a 0 (by decide)).symm
  · exact (a 1 (by decide)).symm
  · exact (a 2 (by decide)).symm
  exact (a 3 (by decide)).symm

theorem Head.four (h : Head x) : run x 4 0=x 2 := by
  have d : Prefix x 2 := h
  cases q : x 2 with
  | false =>
    have f : Has x (-4) 7 0xe := by
      have g : Has x (-4) 6 0xe := d.read (by decide) (by decide +kernel)
      intro i l
      by_cases a : i<6
      · exact g i a
      rw [show i=6 by omega];exact q.symm
    have a := Cone.choices (t:=4) (m:=1) (s:=[0]) f (by decide +kernel)
    simp only [List.mem_singleton,exists_eq_left] at a
    exact (a 0 (by decide)).symm
  | true =>
    have f : Has x (-4) 7 0x4e := by
      have g : Has x (-4) 6 0x4e := d.read (by decide) (by decide +kernel)
      intro i l
      by_cases a : i<6
      · exact g i a
      rw [show i=6 by omega];exact q.symm
    have a := Cone.choices (t:=4) (m:=1) (s:=[1]) f (by decide +kernel)
    simp only [List.mem_singleton,exists_eq_left] at a
    exact (a 0 (by decide)).symm

theorem Head.before (h : Head x) (t : Nat) (l : t<4) :
    run x t 0=beat t := by
  have d : Prefix x 2 := h
  have f : Has x (-3) 5 7 := d.read (by decide) (by decide +kernel)
  have g : Has x (-2) 4 3 := d.read (by decide) (by decide +kernel)
  have a := Cone.choices (t:=3) (m:=1) (s:=[0]) f (by decide +kernel)
  have b := Cone.choices (t:=2) (m:=1) (s:=[1]) g (by decide +kernel)
  simp only [List.mem_singleton,exists_eq_left] at a b
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl
  · exact h 0 (by decide)
  · exact d.cone 1 _ (by decide)
  · exact (b 0 (by decide)).symm
  exact (a 0 (by decide)).symm

end Rule30.Quick.Seven.Library.Steer.Fifth
