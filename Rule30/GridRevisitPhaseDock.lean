import Rule30.GridRevisitPhaseInput
import Rule30.HiddenTileTurnChain

/-!
An all-ticks physical alarm for an effective phase-34 boundary
followed by a single distinguishing bit at a known date. The
installer knows only the date and starting phase. The exact
arrival, the raw idle pairs and the answer are never its inputs.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Dock
open HiddenTile HiddenFollow.Phase
open Ruler (frame)
open Restart (under rewind ladder Past base)
open Register (detector)

def invert : Turn.Command := ⟨true,true⟩
def size (d : Nat) := (11*(d+78+69)+49)/10
def port (d : Nat) := Turn.origin (size d) 1
def seam (d : Nat) := port d-↑d
def date (d : Nat) := Turn.report (size d) (d+78)
def tone (p t : Nat) := pair (p+t)
def terminal (d : Nat) := Turn.chain (size d) [invert]
def receiver (p d : Nat) := under (tone p) (port d) d (terminal d)

variable {x : Row} {p d t : Nat}

private theorem equivalent (q : Fin 4) (y : Nat → Bool) (i : Nat) :
    ladder q.val y (i+1)=ladder (eff q.val) y (i+1) := by
  induction i with
  | zero =>
    exact (by decide : ∀q : Fin 4, ∀b : Bool,
      Station.prepend (q.val.testBit 0,q.val.testBit 1) b =
      Station.prepend ((eff q.val).testBit 0,(eff q.val).testBit 1) b) q (y 0)
  | succ i ih => rw [ladder,ih];rfl

theorem restore {j : Int} {y : Row}
    (h : ∀i,i<j-↑d → x i=under (tone p) j d y i)
    (g : ∀k,k<d → Border (frame x k) (j-↑d) (p+k)) :
    ∀i,i<j → run x d i=y i := by
  let z := fun r : Nat => y (j-↑r-1)
  have trace (r u : Nat) (e : r+u=d) :
      ∀ i : Nat, frame x r ((j-↑d)-↑i-1)=rewind (tone p) r u z i := by
    induction r generalizing u with
    | zero =>
      intro i
      rw [Ruler.origin,h _ (by omega),under,
        show (j-↑d-((j-↑d)-↑i-1)-1).toNat=i by omega,show u=d by omega]
    | succ r ih =>
      obtain ⟨q,b,v⟩ := (g r (by omega)).small
      apply Restart.recover b (y:=rewind (tone p) (r+1) u z)
      intro i
      rw [equivalent,v,ih (u+1) (by omega)]
      rfl
  intro i hi
  have a := trace d 0 rfl (j-i-1).toNat
  rw [frame,show (j-↑d)-↑(j-i-1).toNat-1+↑d=i by omega,rewind] at a
  dsimp only [z] at a
  rwa [show j-↑(j-i-1).toNat-1=i by omega] at a

theorem realized (h : ∀i,i<seam d → x i=receiver p d i)
    (g : ∀k,k<d → Border (frame x k) (seam d) (p+k)) :
    ∀i,i<port d → run x d i=terminal d i :=
  restore h g

theorem finite (p d : Nat) :
    Past (receiver p d) (base (Turn.extent (size d) 78)-4*↑d) := by
  have g : Past (terminal d) (base (Turn.extent (size d) 78)) :=
    Turn.west (size d) [invert]
  exact g.underneath (by unfold Restart.base port Turn.origin Turn.port Buffer.center;omega) _ _

theorem signal (h : ∀i,i<seam d → x i=receiver p d i)
    (g : ∀k,k<d → Border (frame x k) (seam d) (p+k)) (s : Nat) :
    detector.fires (run x s) ↔ s=date d ∧ frame x d (seam d)=false := by
  let b := run x d (port d)
  have q : Turn.State (run x d) (size d) b [invert] := ⟨rfl,realized h g⟩
  have z := q.next
  have w : ∀i,i<Turn.port (size d) → run x (d+78) i=Turn.dock (size d) i := by
    rw [run_add]
    simpa [Turn.origin,Turn.chain] using z.2
  have u : run x (d+78) (Turn.port (size d))=(!b) := by
    rw [run_add,←show Turn.origin (size d) [].length=Turn.port (size d) by
      simp [Turn.origin],z.1]
    simp [invert,Turn.Command.action]
  rw [frame,seam,Int.sub_add_cancel,←show b=run x d (port d) by rfl,show (b=false) ↔ (!b)=true by simp,
    ←u]
  apply Turn.alarm _ (by unfold size;omega)
  rw [run_add]
  exact Turn.docked w

theorem detect (h : ∀i,i<seam d → x i=receiver p d i)
    (g : ∀k,k<t → Border (frame x k) (seam d) (p+k))
    (q : State.low.On (frame x t) (seam d)) (u : d≤t) (a : (p+d)%34=18) (s : Nat) :
    detector.fires (run x s) ↔ s=date d ∧ t=d := by
  rw [signal h (fun k l => g k (by omega))]
  by_cases e : t=d
  · subst t
    have b := q 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,show State.low.code.testBit 0=false by decide] at b
    simp [b]
  obtain ⟨v,b,w⟩ := (g d (by omega)).small
  have f := b 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at f
  rw [pair,a] at w
  have y : v.val.testBit 0=true := (by decide : ∀v : Fin 4,eff v.val=3 → v.val.testBit 0=true) v w
  simp [f,y,e]

end Rule30.Grid.Revisit.PhaseCounter.Dock
