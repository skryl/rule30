import Rule30.CompassBellApertureSevenSoundPortRivetAbacusRead

/-! At all the command reads after time zero, the two occupied
indicators are complementary. Both start low. Both were low
also at the immediately preceding tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data)

variable {x : Row} {p : Data} {w : Word} {t i k : Nat}

theorem Install.trace (h : Install x p w) (l : t≤first w.length)
    (a : i<w.length) (b : Nat) (r : b<11) :
    mark (run x t) w.length t i (↑b)=(evolve (flag w[i]) (t%8)).testBit b := by
  have v := ((h.bank i a).after t (m:=11) (by unfold spacing;omega) b r).symm
  have z := laps (flagTable w[i]).1 (t/8) (t%8)
  rw [Nat.div_add_mod] at z
  rw [z] at v
  exact v

private theorem blank :
    ∀u : Bool,∀r : Fin 11,5≤r.val →
      (flag u).testBit r.val=false ∧ (evolve (flag u) 3).testBit r.val=false :=
  by decide +kernel

theorem Install.initialFlag (h : Install x p w) (a : i<w.length) :
    mark x w.length 0 i 0=false ∧ mark x w.length 0 i 2=false ∧
    mark x w.length 0 i 4=w[i] ∧
    ∀r : Int,5≤r → r≤10 → mark x w.length 0 i r=false := by
  have v : ∀u : Bool,(flag u).testBit 0=false ∧ (flag u).testBit 2=false ∧
      (flag u).testBit 4=u := by decide +kernel
  have z := h.trace (t:=0) (by omega) a
  refine ⟨(z 0 (by decide)).trans (v w[i]).1,(z 2 (by decide)).trans (v w[i]).2.1,
    (z 4 (by decide)).trans (v w[i]).2.2,?_⟩
  intro r b c
  rw [←Int.toNat_of_nonneg (by omega : 0≤r)]
  exact (z r.toNat (by omega)).trans (blank w[i] ⟨r.toNat,by omega⟩ (by dsimp;omega)).1

theorem Install.flags (h : Install x p w) (l : t≤first w.length) (v : t%8=3) :
    Flags (run x t) w t := by
  intro i a
  have z := h.trace l a
  rw [v] at z
  obtain ⟨_,_,_,e,f,g,_⟩ := flagTable w[i]
  refine ⟨(z 0 (by decide)).trans e,(z 2 (by decide)).trans f,
    (z 4 (by decide)).trans g,?_⟩
  intro r b c
  rw [←Int.toNat_of_nonneg (by omega : 0≤r)]
  exact (z r.toNat (by omega)).trans (blank w[i] ⟨r.toNat,by omega⟩ (by dsimp;omega)).2

theorem Install.fresh (h : Install x p w) (l : t≤first w.length)
    (v : t%8=3) (a : i<w.length) :
    mark (run x (t-1)) w.length (t-1) i 0=false ∧
    mark (run x (t-1)) w.length (t-1) i 2=false ∧
    mark (run x t) w.length t i 0=(!w[i]) ∧ mark (run x t) w.length t i 2=w[i] := by
  have z := h.trace (t:=t-1) (by omega) a
  rw [show (t-1)%8=2 by omega] at z
  obtain ⟨_,e,f,_⟩ := flagTable w[i]
  exact ⟨(z 0 (by decide)).trans e,(z 2 (by decide)).trans f,
    (h.flags l v i a).left,(h.flags l v i a).right⟩

theorem through (h : Good w.length) (l : k≤finish w.length) :
    time w.length k≤first w.length := by
  rw [←coincides]
  generalize finish w.length=n at l ⊢
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (increasing h _))

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
