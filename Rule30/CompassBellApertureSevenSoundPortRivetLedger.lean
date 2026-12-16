import Rule30.CompassBellApertureSevenSoundPortRivetPinSignal
import Rule30.HiddenTilePaceSlice

/-! The count pulse has a shared two-cell interface up to, but
excluding, its first missing high. This includes the last nine ticks
after crossing the last segment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)

def Edge (x : Row) (j : Int) (p : Nat) :=
  Strip x j 2 (HiddenTile.clock false p%4)

variable {x : Row} {j : Int} {p q t : Nat} {bs : List Piece}

theorem Edge.period (h : Edge x j p) (a : p%17=q%17) : Edge x j q := by
  unfold Edge HiddenTile.clock at *
  rwa [←a]

theorem Edge.leftBit (h : Edge x j p) (a : p%17=9) : x j=true := by
  have e := (h.period (q:=9) a) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e

theorem endPair (c : Cold x j p bs) (e : Edge x j p) :
    Edge x (j-↑(Pace.width bs)) (p+Pace.offset bs) := by
  induction bs generalizing j p with
  | nil => simpa [Pace.width,Pace.offset] using e
  | cons b bs ih =>
    rw [Cold] at c
    rw [Pace.width,Pace.offset,←Nat.add_assoc,
      show j-↑(span b+Pace.width bs)=j-↑(span b)-↑(Pace.width bs) by omega]
    exact ih c.2 (piecePair c.1)

set_option maxHeartbeats 4000000 in
theorem lastPair : ∀ i : Fin seam.count, ∀ t : Fin 9,
    2+2*t.val≤seam.width i.val ∧
    (roll (seam.value i.val) t.val)%4=HiddenTile.clock false t.val%4 := by
  decide +kernel

theorem finalEdge (h : seam.On x j) (t : Nat) (l : t<9) : Edge (frame x t) j t := by
  obtain ⟨i,hi,w⟩ := h
  have g (k : Nat) : Strip (frame x k) j (seam.width i-2*k) (roll (seam.value i) k) := by
    induction k with
    | zero => rw [Ruler.origin];exact w
    | succ k ih =>
      rw [show seam.width i-2*(k+1)=seam.width i-2*k-2 by omega]
      exact ih.next
  obtain ⟨a,b⟩ := lastPair ⟨i,hi⟩ ⟨t,l⟩
  dsimp only at a b
  exact (g t).trim (by omega) b

theorem before (h : Hot x j bs) (t : Nat) (l : t<Pace.ticks bs+9) :
    Edge (frame x t) (j-↑(Pace.width bs)) (t+Pace.offset bs) := by
  induction bs generalizing j x t with
  | nil =>
    simp only [Pace.width,Pace.offset,Pace.ticks,Nat.add_zero,Nat.zero_add,
      Int.natCast_zero,Int.sub_zero] at l ⊢
    exact finalEdge h.2 t l
  | cons b bs ih =>
    rw [Pace.ticks] at l
    rw [Pace.width,Pace.offset,
      show j-↑(span b+Pace.width bs)=j-↑(span b)-↑(Pace.width bs) by omega]
    by_cases u : t<Pace.cost b
    · obtain ⟨c,i,hi,w⟩ := h.strip t (by omega)
      have z := List.all_eq_true.mp (Pace.checked b t u) i (List.mem_range.mpr hi)
      rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
      rw [show t+(Pace.phase b+Pace.offset bs)=Pace.phase b+t+Pace.offset bs by omega]
      exact endPair c (w.trim z.1.1 z.1.2)
    have v := ih h.next (t-Pace.cost b) (by omega)
    rw [←Ruler.add,show Pace.cost b+(t-Pace.cost b)=t by omega] at v
    exact v.period (by have := Pace.reset b;omega)

theorem approach (h : Installed x j bs) (t : Nat) (l : t<68+Pace.ticks bs+9) :
    Edge (frame x t) (j-↑(Pace.width bs)) (t+Pace.offset bs) := by
  by_cases a : t<68
  · obtain ⟨c,w⟩ := h.approach t (by omega)
    obtain ⟨g,e⟩ := HiddenTile.guard false ⟨t,a⟩
    exact endPair c (w.trim g e)
  have v := before h.wake (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at v
  exact v.period (by omega)

theorem departure (h : Hot x j bs) :
    frame x (Pace.ticks bs+9) (j-↑(Pace.width bs))=false := by
  rw [h.read _ (Nat.le_refl _),if_pos rfl]

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
