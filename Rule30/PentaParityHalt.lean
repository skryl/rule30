import Rule30.PentaParityScan
import Rule30.PentaVeilRun

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

theorem turn (h : line source v t=[true]) (r : t%4=3) :
    line source v (t+4)=[true] := by
  have a : line source v (t+1)=[false,false,false,true] := by
    rw [tick,h,takeOne,if_pos rfl,emit,r]
    rfl
  rw [show t+4=t+1+1+1+1 from rfl,tick,tick,tick,a]
  rfl

theorem spins (w : Word) (a : w.length%2=1) (h : odd w=true) (n : Nat) :
    line source (input w) (visit w.length+4*n)=[true] := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero,single,h]
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact turn ih (by unfold visit;omega)

def halts (w : Word) := Halts CTS.next CTS.halted (CTS.initial source (input w))

theorem outcome (w : Word) (a : w.length%2=1) :
    halts w ↔ odd w=false := by
  constructor
  · rintro ⟨k,q⟩
    change line source (input w) k=[] at q
    cases e : odd w with
    | false => rfl
    | true =>
      have f := spins w a e (k+1)
      exact False.elim (Veil.earlier_live _ _ _ (by rw [f];simp) k (by omega) q)
  intro h
  refine ⟨visit w.length+1,?_⟩
  change line source (input w) (visit w.length+1)=[]
  rw [tick,single,h]
  rfl

end Rule30.Penta.Parity
