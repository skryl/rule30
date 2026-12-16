import Rule30.CompassBellApertureSevenSoundPortRivetLedgerGate

/-! The two 828-site words bring a bit to the very same site and
time. In the high case this is exactly the accelerator in Gate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

abbrev Data := List Bool

def fast := List.replicate 4 short++List.replicate 4 long
def slow := List.replicate 12 short

variable {x : Row} {j : Int} {bs : List Piece} {b : Bool}

theorem highTap (h : Hot x j (Pace.packet true++bs)) :
    At (frame x 615) (j-726) (long::bs) := by
  have a : Hot x j (slow++middle::long::bs) := h
  have g := enter a.travel
  rw [←Ruler.add,show Pace.ticks slow+39=615 by decide,
      show Pace.width slow=648 by decide,show j-↑(648:Nat)-78=j-726 by omega] at g
  exact g

theorem lowTable : ∀i : Fin (Pace.table long 75).count,
    let p:=Pace.table long 75
    21<p.width i.val ∧ (p.value i.val).testBit 21=false := by
  decide +kernel

theorem lowTap (h : Hot x j (Pace.packet false++bs)) :
    frame x 615 (j-705)=false := by
  have a : Hot x j (fast++long::long::bs) := h
  obtain ⟨_,i,hi,w⟩ := a.travel.strip 75 (by decide)
  obtain ⟨l,g⟩ := lowTable ⟨i,hi⟩
  have q := w 21 l
  rw [g,←Ruler.add,show Pace.ticks fast+75=615 by decide,show Pace.width fast=624 by decide,
      show j-↑(624:Nat)-↑(span long)+↑(21:Nat)=j-705 by change j-↑(624:Nat)-↑(102:Nat)+↑(21:Nat)=_;omega] at q
  exact q

theorem tap (h : Hot x j (Pace.packet b++bs)) : frame x 615 (j-705)=b := by
  cases b with
  | false => exact lowTap h
  | true => simpa only [show j-726+21=j-705 by omega] using (highTap h).high

theorem carry (h : At x j bs) (t : Nat) (l : t<12+Pace.ticks bs+9) :
    Edge (frame (Sentry.flip x (j+21)) t) (j-↑(Pace.width bs)) (39+t+Pace.offset bs) := by
  by_cases a : t<12
  · have c (k : Nat) (r : k≤12) : Cold (frame (Sentry.flip x (j+21)) k) j (39+k) bs := by
      induction k with
      | zero => rw [Ruler.origin];exact coldFlip h.1
      | succ k ih => exact (ih (by omega)).next (h.pair k r)
    exact endPair (c t (by omega)) (h.pair t a)
  have v := before h.resume (t-12) (by omega)
  rw [←Ruler.add,show 12+(t-12)=t by omega] at v
  exact v.period (by omega)

theorem arrived (h : At x j bs) :
    frame (Sentry.flip x (j+21)) (12+Pace.ticks bs+9) (j-↑(Pace.width bs))=false := by
  rw [Nat.add_assoc,Ruler.add]
  exact departure h.resume

theorem physical {t : Nat} (h : At (frame x t) j bs) : At (run x t) (j+↑t) bs := by
  refine ⟨?_,?_⟩
  · have a (p : Nat) (k : Int) (g : Cold (frame x t) k p bs) : Cold (run x t) (k+↑t) p bs := by
      clear h
      induction bs generalizing k p with
      | nil => trivial
      | cons b bs ih =>
        rw [Cold] at g ⊢
        rw [show k+↑t-↑(span b)=k-↑(span b)+↑t by omega]
        refine ⟨fun i l=>?_,ih _ _ g.2⟩
        rw [show k-↑(span b)+↑t+↑i=k-↑(span b)+↑i+↑t by omega]
        exact g.1 i l
    exact a _ _ h.1
  intro i l
  rw [show j+↑t+↑i=j+↑i+↑t by omega]
  exact h.2 i l

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
