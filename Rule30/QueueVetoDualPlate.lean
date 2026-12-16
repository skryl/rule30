import Rule30.QueueVetoDecoyVerdict

/-! A two-input receiver. A leading 011 in moving coordinates
computes the OR of the next two cells after two steps. Everything
west of this output is prepared independently of both operands. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

def drive (t : Nat) := if t=0 then 2 else 1
def stock (j : Int) := Coupler.install (j-31) true
def strip (j : Int) : Row := fun i =>
  if i<j then HiddenTile.Restart.under drive (j+2) 2 (fun k => stock j (k-2)) i
  else decide (i=j+1 ∨ i=j+2)

structure Loaded (x : Row) (r : Int) : Prop where
  lower : ∀ i<r, x i=strip (r-3) i

variable {x : Row} {r : Int}

theorem Loaded.triple (a : Loaded x r) : x (r-3)=false ∧ x (r-2)=true ∧ x (r-1)=true := by
  rw [a.lower _ (by omega),a.lower _ (by omega),a.lower _ (by omega)]
  unfold strip
  simp only [if_neg (show ¬r-3<r-3 by omega),if_neg (show ¬r-2<r-3 by omega),
    if_neg (show ¬r-1<r-3 by omega)]
  exact ⟨decide_eq_false (by omega),decide_eq_true (by omega),decide_eq_true (by omega)⟩

theorem Loaded.next (a : Loaded x r) :
    frame x 1 (r-3)=true ∧ frame x 1 (r-2)=false ∧ frame x 1 (r-1)= !(x r || x (r+1)) := by
  obtain ⟨p,q,s⟩ := a.triple
  rw [HiddenTile.advance x 0 (r-3),HiddenTile.advance x 0 (r-2),HiddenTile.advance x 0 (r-1),
    Ruler.origin,show r-3+1=r-2 by omega,show r-3+2=r-1 by omega,show r-2+1=r-1 by omega,
    show r-2+2=r by omega,show r-1+1=r by omega,show r-1+2=r+1 by omega,p,q,s]
  simp [localRule]

theorem Loaded.output (a : Loaded x r) :
    frame x 2 (r-3)=(x r || x (r+1)) := by
  obtain ⟨p,q,s⟩ := a.next
  rw [HiddenTile.advance x 1,show r-3+1=r-2 by omega,show r-3+2=r-1 by omega,p,q,s]
  simp [localRule]

theorem Loaded.guard (a : Loaded x r) (i : Int) (l : i<r-3) :
    frame x 2 i=stock (r-3) i := by
  have q : ∀ k<r-3+2, run x (0+2) k=(fun j => stock (r-3) (j-2)) k := by
    apply HiddenTile.Restart.realized (c:=drive)
    · intro j e
      rw [run,a.lower _ (by omega),strip,if_pos (by omega)]
    intro t f k g
    rw [show r-3+2-↑(2:Nat)-↑(0:Nat)=r-3 by omega,Nat.zero_add]
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simpa only [Ruler.origin,Int.natCast_zero,Int.add_zero] using
        (show x (r-3)=(drive 0).testBit 0 from a.triple.1)
    · rw [Ruler.origin,show r-3+↑(1:Nat)=r-2 by omega,a.triple.2.1];rfl
    · rw [Int.natCast_zero,Int.add_zero,a.next.1];rfl
    rw [show r-3+↑(1:Nat)=r-2 by omega,a.next.2.1];rfl
  rw [Nat.zero_add] at q
  rw [frame,q _ (by omega)]
  simp

theorem Loaded.panel (a : Loaded x r) :
    Coupler.Panel (frame x 2) (r-3-31) :=
  (Coupler.panel _ true).free (fun _ h => a.guard _ (by omega))

end Rule30.QueueVeto.Frontier.Dual
