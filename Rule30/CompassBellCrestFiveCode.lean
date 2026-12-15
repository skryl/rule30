import Rule30.CompassBellCrestFiveChain

namespace Rule30.HiddenTile.Difference.Pivot.Five
open Restart (Bits Past install installed)
open Port (port contact center extent)
open Buffer (spanTime)

def first (k : Nat) := origin (margin k) k
def size (k : Nat) := extent (margin k) (duration k)
def date (k : Nat) := contact (margin k) (duration k)+20
def send (q : Q) (bs : Bits) : Row := fun i =>
  if i<first bs.length then chain (margin bs.length) bs i
  else (word q).testBit (i-first bs.length).toNat

theorem outer (q : Q) (bs : Bits) : Past (send q bs) (Restart.base (size bs.length)) := by
  intro i hi
  rw [send,if_pos (by unfold first origin port center;unfold Restart.base at hi;omega)]
  exact west _ _ i hi

def code (q : Q) (f : Bits → Bits) :=
  install (fun w => size (f w).length) (fun w => first (f w).length+5)
    (fun w => send q (f w))

theorem initial (q : Q) (f : Bits → Bits) (w : Bits) :
    State ((code q f).row w) (margin (f w).length) q (f w) := by
  have h := installed (size:=fun v => size (f v).length)
    (endAt:=fun v => first (f v).length+5) (row:=fun v => send q (f v)) (w:=w) (outer q (f w))
  change ∀i,i<first (f w).length+5 → (code q f).row w i=send q (f w) i at h
  constructor
  · change Strip _ (first (f w).length) 5 _
    intro i hi
    rw [h _ (by omega),send,if_neg (by omega),
      show (first (f w).length+↑i-first (f w).length).toNat=i by omega]
  change ∀ i<first (f w).length,(code q f).row w i=_
  intro i hi
  rw [h _ (by omega),send,if_pos hi]

theorem bounds (q : Q) (f : Bits → Bits) (w : Bits) :
    first (f w).length=854+156*↑(f w).length ∧ date (f w).length=5529+1033*(f w).length ∧
      ((code q f).data w).length=22929+4288*(f w).length := by
  simp only [code,install,List.length_ofFn]
  unfold first origin port center date size extent contact duration margin spanTime Restart.base
  omega

theorem correct (q : Q) (f : Bits → Bits) (w : Bits) :
    Outcome ((code q f).row w) 0 (bit (execute q (f w))) (date (f w).length) :=
  (initial q f w).correct (Nat.le_refl _)

def Formula.code (f : Formula) := Five.code .c f.instructions

theorem Formula.computed (f : Formula) (w : Bits) :
    Outcome (f.code.row w) 0 (f.eval w) (date f.program.length) := by
  have h := correct .c f.instructions w
  rw [f.result,instructions,List.length_map] at h
  exact h

theorem Formula.detect (f : Formula) (w : Bits) :
    detector.eventually (f.code.row w) ↔ f.eval w=true :=
  outcome (f.computed w)

theorem Formula.length (f : Formula) (w : Bits) :
    date f.program.length=5529+1033*f.program.length ∧
    (f.code.data w).length=22929+4288*f.program.length := by
  have h := bounds .c f.instructions w
  rw [instructions,List.length_map] at h
  exact h.2

theorem Formula.observed (f : Formula) (w : Bits) (as bs : Bits) (eq : f.instructions w=as++bs) :
    Strip (run (f.code.row w) (duration as.length))
      (origin (margin f.program.length) bs.length) 5 (word (execute .c as)) := by
  have h := initial .c f.instructions w
  have z : (f.instructions w).length=f.program.length := by rw [instructions,List.length_map]
  rw [z,eq] at h
  exact h.exposed as

end Rule30.HiddenTile.Difference.Pivot.Five
