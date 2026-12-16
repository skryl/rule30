import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.ForwardLoomRetryClock

/-! Transplanting a packet predicate requires its original timing contract.
Every Track queue on the blank-tail Queue encoding already displays the
four cells of Retry at ordinary tick 2, independently of the input. -/
namespace Rule30.TrackRetry

open DoubleRelay.Bobbin.Track hiding frame
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Retry (packet)
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option Elab.async false

def first (p : CTS.Program) : Fin p.size := ⟨0,p.positive⟩

def v := signals [false,false,true,false,false,false,false,false,false,false,false,false]
def known (i : Int) := v.testBit (i-1).toNat

theorem firstWord (P : Word) : signals ((Shape.table P).rules (first _))=v := rfl


theorem seed (P : Word) (i : Int) (l : 2≤i) (h : i≤11) :
    (panel (Shape.table P)).e.seed i=known i := by
  let p := Shape.table P
  have a := enough p (first p)
  rw [show signals (p.rules (first p))=v from firstWord P] at a
  have b : 10≤v.log2 := (Nat.le_log2 (by decide)).mpr (by decide)
  have e : 11≤(data p).length := by
    rw [length,show p.size=8 by rfl]
    omega
  change HeadSplit.header (data p).length (Watched.pack (data p)) i=known i
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),Watched.pack_bit]
  have f := cell p (first p) (i-1).toNat (by omega)
  rw [show (first p).val=0 from rfl,Nat.mul_zero,Nat.zero_add,firstWord] at f
  exact f

theorem initial (P w : Word) (i : Int) (l : 2≤i) (h : i≤9) :
    (code (Shape.table P)).row w i=frame known 1 i := by
  let q := panel (Shape.table P)
  have a (s : Nat) (j : Int) (x : 2≤j) (y : j≤11) :
      q.e.phase s j=known j := (q.e.reset s j (by change 0≤j;omega)).trans (seed P _ x y)
  rw [encoded,install,Panel.deck,Turn.Panel.stream]
  rw [show q.age q.cap=1 by unfold Tally.Board.age Tally.Board.L;omega]
  simp only [frame,run,Rule30.step]
  rw [a _ _ (by omega) (by omega),a _ _ (by omega) (by omega),a _ _ (by omega) (by omega)]


theorem window (P w : Word) (t : Nat) (i : Int) (l : 2+t≤i) (h : i+↑t≤9) :
    run ((code (Shape.table P)).row w) t i=run (frame known 1) t i := by
  induction t generalizing i with
  | zero => exact initial P w i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega) (by omega),
        ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]

theorem tickTwo (P w : Word) :
    packet (run ((code (Shape.table P)).row w) 2) := by
  rw [packet,window P w 2 4 (by decide) (by decide),window P w 2 5 (by decide) (by decide),
    window P w 2 6 (by decide) (by decide),window P w 2 7 (by decide) (by decide)]
  decide

theorem fixed (w : Word) : packet (run (Fixed.encoding.row w) 2) :=
  tickTwo Fixed.P w

theorem twin (w : Word) : packet (run ((code Twin.Fixed.program).row w) 2) :=
  tickTwo Twin.Fixed.P w


def away : Fin 1 → Two.Instr (Fin 1) := fun _ => .incX 0

theorem falseAlarm (s : Two.Config (Fin 1)) :
    let w := Fixed.input away s
    packet (run (Fixed.encoding.row w) 2) ∧
      ¬ Fixed.report (Fixed.encoding.row w) := by
  dsimp only
  refine ⟨fixed _,?_⟩
  rw [Fixed.moving]
  rintro ⟨_,h⟩
  cases h

/-- The historic sender only checks every 86009 ticks. Tick 2
is a counterexample to continuous listening, separate from its clock. -/
theorem outside (k : Nat) : ForwardLoom.Bobbin.stride*k≠2 := by
  unfold ForwardLoom.Bobbin.stride
  omega

end Rule30.TrackRetry
