import Rule30.CompassBellApertureSevenSoundPortRivetLedger

/-! A single change during a standard middle crossing saves 17 ticks.
At tick 39 the changed cell is high before the intervention. No other
upper bit, program symbol or receiver cell is changed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def ordinary := 0x73decab4f7b
def altered := 0x73dec8b4f7b
def trace (k : Nat) := Pin.follow altered (2^43-1) k
def At (x : Row) (j : Int) (bs : List Piece) :=
  Cold x j 39 bs ∧ Strip x j 43 ordinary

variable {x : Row} {j : Int} {bs : List Piece}

theorem entryBits : ∀ i : Fin (Pace.table middle 39).count,
    let b:=Pace.table middle 39
    43≤b.width i.val ∧ b.value i.val%2^43=ordinary := by
  decide +kernel

theorem enter (h : Hot x j (middle::bs)) : At (frame x 39) (j-78) bs := by
  obtain ⟨c,i,hi,w⟩ := h.strip 39 (by decide)
  obtain ⟨a,b⟩ := entryBits ⟨i,hi⟩
  exact ⟨c,w.trim a b⟩

theorem coldFlip (c : Cold x j 39 bs) : Cold (Sentry.flip x (j+21)) j 39 bs := by
  suffices e : ∀p r, r≤j → Cold x r p bs → Cold (Sentry.flip x (j+21)) r p bs from
    e 39 j (by omega) c
  clear c
  induction bs with
  | nil => intros;trivial
  | cons a bs ih =>
    intro p r l q
    rw [Cold] at q ⊢
    refine ⟨fun i h=>?_,ih _ _ (by omega) q.2⟩
    rw [Sentry.flip,Tower.trial,if_neg (by omega)]
    exact q.1 i h

theorem At.high (h : At x j bs) : x (j+21)=true := h.2 21 (by decide)

theorem At.known (h : At x j bs) :
    Pin.Known (Sentry.flip x (j+21)) j altered (2^43-1) := by
  apply Pin.HasKnown
  intro i l
  have m : ∀ k : Fin 43, altered.testBit k.val=
      if k.val=21 then !ordinary.testBit k.val else ordinary.testBit k.val := by
    decide +kernel
  have z := m ⟨i,l⟩
  dsimp only at z
  rw [Sentry.flip,Tower.trial,h.2 i l,z]
  split
  · rw [if_pos (by omega),show i=21 by omega,h.high];rfl
  rw [if_neg (by omega)]

theorem during : ∀ t : Fin 12,∀ i : Fin 2,
    (trace t.val).2.testBit i.val=true ∧
    (trace t.val).1.testBit i.val=(HiddenTile.clock false (39+t.val)%4).testBit i.val := by
  decide +kernel

theorem At.pair (h : At x j bs) (t : Nat) (l : t<12) :
    Edge (frame (Sentry.flip x (j+21)) t) j (39+t) := by
  intro i hi
  obtain ⟨v,a⟩ := during ⟨t,l⟩ ⟨i,hi⟩
  dsimp only at v a
  rw [frame,show j+↑i+↑t=j+↑t+↑i by omega,←h.known.advance t i v]
  exact a

theorem finish : ∀ i : Fin (seam.width 2),
    (trace 12).2.testBit i.val=true ∧ (trace 12).1.testBit i.val=(seam.value 2).testBit i.val := by
  decide +kernel

theorem At.resume (h : At x j bs) : Hot (frame (Sentry.flip x (j+21)) 12) j bs := by
  have a (t : Nat) (l : t≤12) : Cold (frame (Sentry.flip x (j+21)) t) j (39+t) bs := by
    induction t with
    | zero => rw [Ruler.origin];exact coldFlip h.1
    | succ t ih => exact (ih (by omega)).next (h.pair t l)
  refine ⟨(a 12 (by decide)).phase_eq (by decide),2,by decide,fun i g=>?_⟩
  obtain ⟨v,e⟩ := finish ⟨i,g⟩
  dsimp only at v e
  rw [frame,show j+↑i+↑(12:Nat)=j+↑(12:Nat)+↑i by omega,←h.known.advance 12 i v]
  exact e

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
