import Rule30.ForwardLoomB75PulseStation

/-! A one-column marker for both values of a live B75 offer. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse
set_option Elab.async false

def offered (x : Row) := packet x=3 ∨ packet x=19
def mark (x : Row) := x 2=true ∧ step x 2=false ∧ run x 2 2=true

def fires (s : Nat) (c : Bool) : Bool :=
  s.testBit 1 && !(localRule (s.testBit 0) (s.testBit 1) (s.testBit 2)) &&
    localRule (localRule c (s.testBit 0) (s.testBit 1))
      (localRule (s.testBit 0) (s.testBit 1) (s.testBit 2))
      (localRule (s.testBit 1) (s.testBit 2) (s.testBit 3))

theorem readings (x : Row) : mark x ↔ fires (packet x) (x 0)=true := by
  change (x 2=true ∧ localRule (x 1) (x 2) (x 3)=false ∧
    localRule (localRule (x 0) (x 1) (x 2))
      (localRule (x 1) (x 2) (x 3)) (localRule (x 2) (x 3) (x 4))=true) ↔
        fires (bits (x 1) (x 2) (x 3) (x 4) (x 5)) (x 0)=true
  generalize x 0 = a, x 1 = b, x 2 = d, x 3 = e, x 4 = f, x 5 = g
  revert a b d e f g
  decide +kernel

variable {x : Row} {p : Bool} {k : Nat}

theorem marked (h : Stage x p k) (l : k<8) :
    mark x ↔ k=0 ∧ offered x := by
  have z := h.1 0
  simp only [Int.natCast_zero,Int.neg_zero,head] at z
  rw [readings,z]
  exact (by decide +kernel : ∀b : Bool,∀j : Fin 8,∀s : Fin 32,
    (mask b j.val).testBit s.val=true →
      (fires s.val (clock j.val)=true ↔ j.val=0 ∧ (s.val=3 ∨ s.val=19)))
    p ⟨_,l⟩ ⟨_,bound _⟩ h.2

theorem every (h : Ready x) (t : Nat) :
    mark (run x t) ↔ t%8=0 ∧ offered (run x t) := by
  have a := marked ((h.laps (t/8)).through (t%8) (by omega)) (by omega)
  rw [←run_add,Nat.div_add_mod] at a
  exact a

theorem prepared (h : Ready x) {t : Nat} (m : mark (run x t)) :
    Ready (run x t) ∧ offered (run x t) := by
  obtain ⟨a,b⟩ := (every h t).mp m
  have w := h.laps (t/8)
  rw [show 8*(t/8)=t by omega] at w
  exact ⟨w,b⟩

def gate (x : Row) (b : Bool) :=
  West x 3 ∧ x 1=false ∧ x 2=false ∧ x 3=false ∧ x 4=b

theorem gate.stage {b : Bool} (h : gate x b) : Stage x b 3 := by
  refine ⟨h.1,?_⟩
  obtain ⟨_,a,c,d,e⟩ := h
  unfold packet
  rw [a,c,d,e]
  exact (by decide +kernel : ∀f g : Bool,
    (mask f 3).testBit (bits false false false f g)=true) _ _

theorem load (h : Ready x) (v : offered x) :
    gate (run x 3) (event (packet x)) := by
  refine ⟨(h.through 3 (by decide)).1,?_⟩
  have u : packet (run x 3)=changed (changed (changed (packet x) true (x 6))
      true (step x 6)) true (step (step x) 6) := by
    have clocked (k : Nat) (l : k<3) : run x k 0 = true := by
      have g := (h.through k (by omega)).1 0
      simpa [head,clock,show k%8≠7 by omega] using g
    have c := clocked 0 (by decide)
    have d := clocked 1 (by decide)
    have e := clocked 2 (by decide)
    simp only [run] at c d e ⊢
    rw [change,e,change,d,change,c]
  have w : packet (run x 3)%16 = if event (packet x) then 8 else 0 := by
    rw [u]
    rcases v with a|a <;> rw [a] <;>
      generalize x 6=r, (step x) 6=s, (step (step x)) 6=t <;>
        revert r s t <;> decide +kernel
  exact (by decide +kernel : ∀a c d e f g : Bool,
      bits a c d e f%16=(if g then 8 else 0) →
      a=false ∧ c=false ∧ d=false ∧ e=g)
    _ _ _ _ (run x 3 5) _ w

theorem offer {t : Nat} (h : Ready x) (m : mark (run x t)) :
    gate (run x (t+3)) (event (packet (run x t))) := by
  obtain ⟨a,b⟩ := prepared h m
  rw [run_add]
  exact load a b

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
