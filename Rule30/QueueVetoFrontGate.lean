import Rule30.QueueVetoParityResult
import Rule30.CyclicScanDuetChain

/-! Convert the last literal XOR stage to a propagating
first difference. One extra ordinary tick puts the output
in front of two complementary guard cells and a blank west. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open HiddenTile

def high : Row := fun _ => true
def gate (j : Int) := Duet.lay j false high

private theorem extend {x : Row} {k p : Nat} {d : Int}
    (l : p<2^k) (h : Strip x d k p) (m : Nat) :
    ∃ u<2^m, Strip x d (k+m) (p+2^k*u) := by
  induction m with
  | zero => exact ⟨0,by decide,by simpa⟩
  | succ m ih =>
    obtain ⟨u,a,r⟩ := ih
    have g : p+2^k*u<2^(k+m) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le (show p+2^k*u<2^k*(u+1) by rw [Nat.mul_succ];omega)
        (Nat.mul_le_mul_left _ a)
    rcases r.branch with f|f
    · refine ⟨u,by rw [Nat.pow_succ];omega,?_⟩
      rwa [Nat.mod_eq_of_lt g] at f
    refine ⟨u+2^m,by rw [Nat.pow_succ];omega,?_⟩
    rw [Nat.mod_eq_of_lt g] at f
    rw [Nat.mul_add,←Nat.pow_add,show p+(2^k*u+2^(k+m))=2^(k+m)+(p+2^k*u) by omega]
    exact f

set_option maxHeartbeats 1800000 in
private theorem endCheck : ∀ e : Bool, ∀ u : Fin 64,
    let a := Duet.word false e u.val
    (Vote.evolve a 9).testBit 1=true ∧
    (Vote.evolve a 10).testBit 0=(!e) ∧
    (Vote.evolve a 10).testBit 1=false ∧
    (Vote.evolve a 10).testBit 2=e := by decide +kernel

variable {x : Row} {j : Int} {e : Bool}

private theorem test (h : Duet.Entry x j (gate j) e) :
    frame x 9 (j-16+1)=true ∧ frame x 10 (j-16)=(!e) ∧
    frame x 10 (j-16+1)=false ∧ frame x 10 (j-16+2)=e := by
  have a : Duet.Entry x j (Duet.lay j false high) e := h
  have f : Strip x (j-16) 17 (Duet.word false e 0) := by
    apply a.strip.trim (by decide)
    generalize Duet.tail x j = v
    exact (show ∀ b : Bool,∀ u : Fin 4, Duet.word false b u.val%2^17=Duet.word false b 0
      by decide) e v
  obtain ⟨u,l,p⟩ := extend (by cases e <;> decide) f 6
  have g : Strip x (j-16) 23 (Duet.word false e u) := by
    simpa [Duet.word] using p
  have r (t : Nat) :
      Strip (frame x t) (j-16) (23-2*t) (Vote.evolve (Duet.word false e u) t) := by
    induction t with
    | zero => rw [Ruler.origin];exact g
    | succ t ih => rw [show 23-2*(t+1)=23-2*t-2 by omega];exact ih.next
  have z := endCheck e ⟨u,l⟩
  have s := ((r 10) 0 (by decide)).trans z.2.1
  rw [Int.natCast_zero,Int.add_zero] at s
  exact ⟨((r 9) 1 (by decide)).trans z.1,s,
    ((r 10) 1 (by decide)).trans z.2.2.1,((r 10) 2 (by decide)).trans z.2.2.2⟩

theorem drop (h : Duet.Entry x j (gate j) e) :
    (∀ i<j-16, frame x 10 i=false) ∧ frame x 10 (j-16)=(!e) ∧
      frame x 10 (j-16+1)=false ∧ frame x 10 (j-16+2)=e := by
  have a : Duet.Entry x j (Duet.lay j false high) e := h
  have w : ∀ i<j-7, run x 9 i=true := by
    change ∀ i<j-7, run x 9 i=high i
    apply Restart.realized (j:=j-7) (t:=0) (d:=9) (c:=Duet.drive)
    · intro i l
      rw [run,a.1 _ (by omega),Duet.lay,if_pos (by omega)]
    intro t l
    rw [show j-7-↑(9:Nat)-↑(0:Nat)=j-16 by omega,Nat.zero_add]
    exact (a.trace t).trim (by omega) ((Duet.checked false e (Duet.tail x j)).1 ⟨t,l⟩)
  have p := test h
  have q (i : Int) (l : i<j-16) : frame x 9 i=true := w _ (by omega)
  refine ⟨?_,p.2⟩
  intro i l
  rw [HiddenTile.advance,q _ l,localRule]
  by_cases u : i+1<j-16
  · rw [q _ u];rfl
  rw [show i+2=j-16+1 by omega,p.1,Bool.or_true]
  rfl

end Rule30.QueueVeto.Frontier
