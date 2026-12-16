import Rule30.BobbinGuardCanal
import Rule30.BobbinGuardEmpty
import Rule30.BobbinGuardPhysical

/-! The actual five-phase receiver prepares a blank strip from
the tap up to coordinate zero. This strip singles out its chosen
rank on every board, independently of any matched tape. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal (Lower)
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (rate speed)
set_option Elab.async false
set_option maxRecDepth 12000

def clearPort : Port := ⟨0,fun _ => false,0⟩
def key (b : Board) := 2^b.index*(1+4*(b.size+1+b.k))
def panel (b : Board) (t : Nat) : Row := fun i => run b.row t (b.point t i)

variable (b : Board)

theorem odd : Odd b.index (key b) := by
  refine ⟨2*(b.size+1+b.k),?_⟩
  rw [key]
  congr 1
  omega

theorem atKey : picture b.baseClock (key b) 0=b.signal := by
  rw [picture,Board.signal,Board.release,Board.unit,Board.scale,Nat.mul_assoc]
  rfl

theorem seated : Ready b.baseClock clearPort b.index := by
  refine ⟨_,odd b,?_,?_⟩
  · have h := b.strict b.index
    have := b.room
    unfold Board.crown QueueVeto.Compare.edge Board.n at h
    change _<0
    omega
  intro i l e
  have d : b.pin<b.baseClock.tap b.index := b.baseClock.decrease b.index
  have h := b.near
  have z := b.duration
  change i<0 at e
  change picture b.baseClock (key b) 0 i=false
  rw [atKey,b.raw i (by unfold Board.cut;omega),Board.pulse,if_pos e]

theorem only (j : Nat) : Ready b.baseClock clearPort j ↔ j=b.index :=
  ⟨fun v => unique v (seated b),fun e => e.symm ▸ seated b⟩

theorem westWall : Lower b.baseClock.x (b.shift-328) 0 := by
  intro i
  change b.line (b.shift-328-↑i)=_
  rw [show b.shift-328-↑i=b.shift+(-328-↑i) by omega]
  exact b.left i

theorem limitBlank {j n δ : Nat} (o : Odd j n) (h : Silent b.baseClock j n δ) :
    ↑j≤b.crown-b.shift+2*↑δ+333 := by
  have g := cutoff (westWall b) o h
  change ↑j≤b.crown-(b.shift-328)+2*↑δ+5 at g
  omega

theorem visible (n δ : Nat) : panel b (b.baseClock.P*n+δ)=picture b.baseClock n δ := by
  funext i
  exact b.physical _ _

theorem physicalEcho {r m n : Nat} (e : Echo b.baseClock r m n) :
    ∀ δ i,b.baseClock.tap r≤i →
      panel b (rate*m+δ) i=panel b (rate*n+δ) i := by
  intro δ i l
  rw [show rate=b.baseClock.P from rfl,visible,visible]
  exact e δ i l

include b in
theorem nominal {i : Nat} {w : Word} (q : Queue.Flare.Focus.Path.live source w i) :
    Board.commandAt w i=rate*age i (line source w i) := by
  rw [BoardBound.date b q,QueueVeto.Bobbin.rateEq]

theorem falseLaunch {j m h : Nat} {w : Word}
    (l : m<age j (line source w j))
    (e : Echo b.baseClock (j+h) m (age j (line source w j)))
    (i : Nat) (q : Queue.Flare.Focus.Path.live source w i) : rate*m≠Board.commandAt w i := by
  rw [nominal b q]
  intro f
  obtain rfl := Nat.eq_of_mul_eq_mul_left speed f
  obtain rfl := sameRank (binary j _) (binary i _) e
  exact Nat.lt_irrefl _ l

end Rule30.ForwardLoom.Bobbin.Guard
