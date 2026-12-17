import Rule30.LampTwiceResult

/-!
Two directions of the same control. On a rising edge of the fifth
cell the next instruction produces zero. On a falling edge it
produces one. In both cases replacing just that cell by its old bit
must reverse the next answer without disturbing the intervening gate.
-/
namespace Rule30.Quick.LampMiss
open Packet Plan.Packed
open Seven.Library.Steer.Picket.Vault
open LampNand (read every)
open LampFifth (before after changed)
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 14000

def slot (t : Nat) := t=1 ∨ t=3 ∨ t=4 ∨ t=5

/-- The local part of the test for the comparison copy. -/
def switched (b : Bool) (x t : Nat) :=
  changed x 4 t && ((sweep x t).testBit 4 == b) &&
    !(before x 4 t).testBit 0 && LampLag.high (after x 4 t) &&
    (mark (after x 4 t) == !b)

/-- An actual output b at the alarm, with a change of the same
polarity at the input of this control. -/
def event (b : Bool) (x : Nat) :=
  enable (Quick.next x) && (mark (Quick.next x) == b) &&
    (switched b x 1 || switched b x 3 || switched b x 4 || switched b x 5)

def validRank (r : Nat) := decide (3≤r ∧ r≤111 ∧ r%2=1)

def start (s : Tree) := decide (∀ i : Fin 8, ∀ j : Fin 1024,
  let x := i.val+8*j.val
  Ready x → every validRank (follow 13 s x)=true ∨ event false x=true)

variable {x y t : Nat}

theorem change_same (b : Bool) (h : Agree x y 13) (l : t≤7) :
    switched b x t=switched b y t := by
  have p : Agree (sweep x t) (sweep y t) (6+(7-t)) :=
    Agree.sweep (h.smaller (by omega))
  have q : Agree (sweep x (t-1)) (sweep y (t-1)) 5 :=
    Agree.sweep (h.smaller (by omega))
  have r : Agree (before x 4 t) (before y 4 t) 6 := by
    apply Agree.sweep
    intro i k
    rw [Nat.testBit_xor,Nat.testBit_xor,p i k]
  have s : Agree (after x 4 t) (after y 4 t) 5 := r.tick false
  unfold switched LampLag.high changed
  rw [p 4 (by omega),q 4 (by decide),r 0 (by decide),s 0 (by decide),s 1 (by decide),
    s.mark (by decide)]

theorem same (b : Bool) (h : Agree x y 13) : event b x=event b y := by
  have p : Agree (Quick.next x) (Quick.next y) 5 := h.sweep
  unfold event enable
  rw [p 0 (by decide),p.mark (by decide),change_same b h (t:=1) (by decide),
    change_same b h (t:=3) (by decide),change_same b h (t:=4) (by decide),
    change_same b h (t:=5) (by decide)]

private theorem allLow : ∀ i : Fin 8, ∀ j : Fin 1024,
    let x := i.val+8*j.val
    Ready x → mark (Quick.next x)=true → event true x=true := by decide +kernel

theorem rising (h : Ready x) : event true x=true ↔ mark (Quick.next x)=true := by
  constructor
  · simp only [event,Bool.and_eq_true,beq_iff_eq]
    exact fun e => e.1.2
  let y := x%2^13
  have z : y<8192 := Nat.mod_lt _ (by decide)
  have a : Agree x y 13 := Agree.truncate x 13
  have f : Agree y x 13 := fun i l => (a i l).symm
  have p : Agree (Quick.next x) (Quick.next y) 5 := a.sweep
  have v := allLow ⟨y%8,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at v
  rw [show y%8+8*(y/8)=y by omega] at v
  rw [same true a,p.mark (by decide)]
  exact v (f.ready (by decide) h)

theorem initial {s : Tree} (p : start s=true) (h : Ready x) (m : event false x=false) :
    3≤rank s (row x) 1 ∧ rank s (row x) 1≤111 ∧ rank s (row x) 1%2=1 := by
  let y := x%2^13
  have z : y<8192 := Nat.mod_lt _ (by decide)
  have a : Agree x y 13 := Agree.truncate x 13
  have f : Agree y x 13 := fun i l => (a i l).symm
  have r : Ready y := f.ready (by decide) h
  have b : event false y=false := (same false f).trans m
  have v := of_decide_eq_true p ⟨y%8,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at v
  rw [show y%8+8*(y/8)=y by omega] at v
  have d : Has (row x) 1 13 y := fun i hi =>
    ((right 0 x i).trans (a i hi)).symm
  rw [walk _ _ _ d]
  exact of_decide_eq_true (read ((v r).resolve_right (by rw [b];decide)) _ _)

end Rule30.Quick.LampMiss
