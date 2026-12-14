import Rule30.QuickClock

namespace Rule30.Quick

def mux (x : Nat) := !x.testBit 0 && x.testBit 3
def augend (x : Nat) := x.testBit 2
def addend (x : Nat) := x.testBit 3 || x.testBit 4
def enable (x : Nat) := x.testBit 0

abbrev Logic (x : Nat) : Prop :=
  (sweep x 3).testBit 0=mux x ∧
  (sweep x 4).testBit 0=(enable x && nand (augend x) (addend x)) ∧
  (sweep x 5).testBit 0=mux x ∧
  (sweep x 6).testBit 0=(enable x && (augend x ^^ addend x)) ∧
  (sweep x 7).testBit 0=false ∧
  (sweep x 7).testBit 1=(next x).testBit 0 ∧
  (next x).testBit 0=nand (enable x) (operand x) ∧
  Ready (next x)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 15000 in
private theorem finite : ∀ a : Fin 2048, Ready a.val → Logic a.val := by decide +kernel

theorem Ready.logic {x : Nat} (h : Ready x) : Logic x := by
  let y := x%2^11
  have a : Agree x y 11 := Agree.truncate x 11
  have b : ∀ d i : Nat, d+i<11 →
      (sweep x d).testBit i=(sweep y d).testBit i := by
    intro d i p
    exact (Agree.sweep (n:=11-d) (t:=d) (x:=x) (y:=y)
      (by rw [show 11-d+d=11 by omega];exact a)) i (by omega)
  have c : Ready y := by
    unfold Ready at *
    rw [←a 0 (by decide),←a 1 (by decide),←a 2 (by decide)]
    exact h
  unfold Logic next Ready mux enable augend addend operand
  rw [b 3 0 (by decide),b 4 0 (by decide),b 5 0 (by decide),b 6 0 (by decide),
      b 7 0 (by decide),b 7 1 (by decide),b 8 0 (by decide),b 8 1 (by decide),
      b 8 2 (by decide),a 0 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide)]
  exact finite ⟨y,Nat.mod_lt _ (by decide)⟩ c

variable {x : Nat}

theorem Ready.next (h : Ready x) : Ready (Quick.next x) := h.logic.2.2.2.2.2.2.2

theorem Ready.update (h : Ready x) : enable (Quick.next x)=nand (enable x) (operand x) :=
  h.logic.2.2.2.2.2.2.1

theorem Ready.at7 (h : Ready x) :
    (sweep x 7).testBit 0=false ∧ (sweep x 7).testBit 1=enable (Quick.next x) :=
  ⟨h.logic.2.2.2.2.1,h.logic.2.2.2.2.2.1⟩

theorem Ready.partial (h : Ready x) (d : Nat) (hd : d≤8) :
    run (row x) d=state d (sweep x d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih (by omega),one,sweep]
    intro e
    rw [show d=7 by omega]
    exact h.at7.1

theorem Ready.pass (h : Ready x) : run (row x) 8=row (Quick.next x) := by
  rw [h.partial _ (by decide)]
  rfl

theorem Ready.stable (h : Ready x) (n : Nat) : Ready (word x n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

theorem Ready.round (h : Ready x) (n : Nat) :
    run (row x) (8*n)=row (word x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,run_add,ih,(h.stable n).pass,word]

theorem Ready.phase (h : Ready x) (n d : Nat) (hd : d≤8) :
    run (row x) (8*n+d)=state d (sweep (word x n) d) := by
  rw [run_add,h.round,(h.stable n).partial d hd]

end Rule30.Quick
