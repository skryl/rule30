import Rule30.WatchHeadCanalTwinNorProgram

/-! Arbitrary programs, including the empty program. The monitor
receives no clock, coordinates, input bits or program length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Rule30.CyclicScan
open Twin (Station Bits Code stack)
open ForwardLoom.Braid (view)
open ForwardLoom.Braid.Trio (stored)
open Meter.Thirteen
open TwinGate.Line (Answers)
set_option Elab.async false

def Shown (x : Row) (d : Int) (z : Bits) :=
  x (d+10)=z.1 ∧ x (d+6)=z.2 ∧ x d=true ∧ x (d+8)=true

def date (k n : Nat) := 20410*k+1755+1677*n

variable {x : Row} {b d : Int} {p : Code} {z : Bits} {i k n r : Nat}

theorem Prepared.visible (h : Prepared x d p r k z) : Shown x d z := by
  simpa only [Shown,view,Int.add_zero] using h.2.atCells

theorem finalStation (p : Code) (z : Bits) (e : Row) (k n : Nat) :
    Ready (run (install p z e k n) (duration k)) (source (duration k) n)
      (Twin.eval p 0 z k) :=
  (mounted p z e k n).finish

theorem result (p : Code) (z : Bits) (e : Row) (k n : Nat) :
    let x := install p z e k n
    (∀i≤k,Shown (run x (157*i)) (location k n i) (Twin.eval p 0 z i)) ∧
    Answers (run x) (accepts (Twin.eval p 0 z k)) (date k n) ∧
    ((∃t,Cycle.alarm (run x) t) ↔ Twin.eval p 0 z k=(false,false)) := by
  have r := (natural (finalStation p z e k n)).answers
  rw [show tick (duration k) n=date k n by unfold tick duration date;omega] at r
  have g (u : Bits) : accepts u=true ↔ u=(false,false) := by
    rcases u with ⟨a,b⟩;cases a <;> cases b <;> decide
  exact ⟨fun i l => ((mounted p z e k n).follow l).visible,r,r.1.trans (g _)⟩

theorem exterior (p : Code) (z : Bits) (e : Row) (k n : Nat) :
    let x := install p z e k n
    Lower x (533*↑(n+1:Nat)) 11 ∧
    ∀j,start k n+10<j → x j=e (-start k n+j) := by
  have a := protectedPast (finalStation p z e k n).1 (i:=0) (by omega)
  refine ⟨by simpa only [bound,Int.natCast_zero,Int.mul_zero,Int.zero_add,run] using a,?_⟩
  intro j l
  rw [install,view,Twin.attach,if_neg (by omega),if_neg (by omega)]

theorem inputs (p : Code) (z w : Bits) (e : Row) (k n : Nat) (j : Int)
    (a : j≠start k n+10) (b : j≠start k n+6) :
    install p z e k n j=install p w e k n j := by
  simp only [install,view,Twin.attach]
  split
  · rfl
  split
  · have h : ∀u v i l : Bool,∀s : Fin 11,s.val≠10 → s.val≠6 →
        (stored u v true).testBit s.val=(stored i l true).testBit s.val := by decide +kernel
    have c : (-start k n+j).toNat ≠ 10 := by omega
    have d : (-start k n+j).toNat ≠ 6 := by omega
    exact h z.1 z.2 w.1 w.2 ⟨(-start k n+j).toNat,by omega⟩ c d
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
