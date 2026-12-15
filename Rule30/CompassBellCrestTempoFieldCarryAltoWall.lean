import Rule30.CompassBellCrestTempoFieldCarryAltoRun

/-! Two ticks of the Mast exterior are a shift by 312 cells. A short 010 in each prescribed block synchronizes the inverse. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def backPhase (t : Nat) := (22-t%14)%14
def offset : Nat → Nat
  | 0 => 6 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 6 | 5 => 17 | 6 => 11
  | 7 => 3 | 8 => 0 | 9 => 1 | 10 => 19 | 11 => 1 | 12 => 0 | _ => 7
def key (t : Nat) := 1+52*t+offset (t%14)

theorem prior (p n : Nat) (l : p<14) :
    Mast.west p (n+2)=(Mast.west ((p+1)%14) (n+1) ^^ (Mast.west p (n+1) || Mast.west p n)) :=
  Mast.back (n+1) _ l

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem basis : ∀p : Fin 14,
    Mast.west ((p.val+2)%14) 1=Mast.west p.val 313 ∧
    Mast.west ((p.val+2)%14) 2=Mast.west p.val 314 := by
  decide +kernel

theorem moved (n : Nat) : ∀p,p<14 →
    Mast.west ((p+2)%14) (1+n)=Mast.west p (1+n+312) ∧
    Mast.west ((p+2)%14) (1+n+1)=Mast.west p (1+n+1+312) := by
  induction n with
  | zero => exact fun p l => basis ⟨p,l⟩
  | succ n ih =>
    intro p l
    refine ⟨(ih p l).2,?_⟩
    rw [show 1+(n+1)+1=1+n+2 by omega,show 1+n+2+312=1+n+312+2 by omega,
      prior _ _ (by omega),prior p _ l,show ((p+2)%14+1)%14=(((p+1)%14)+2)%14 by omega,
      (ih ((p+1)%14) (by omega)).2,(ih p l).2,(ih p l).1,
      show 1+n+1+312=1+n+312+1 by omega]

theorem translated (d n : Nat) :
    Mast.west ((1+2*d)%14) (1+n)=Mast.west 1 (1+n+312*d) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [show (1+2*(d+1))%14=((1+2*d)%14+2)%14 by omega,
      (moved n _ (by omega)).1,show 1+n+312=1+(n+312) by omega,ih]
    congr 1;omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem search : ∀t : Fin 14,
    key t.val+4≤1+52*(t.val+1) ∧
    Mast.west (backPhase t.val) (key t.val)=false ∧
    Mast.west (backPhase t.val) (key t.val+1)=true ∧
    Mast.west (backPhase t.val) (key t.val+2)=false := by
  decide +kernel

theorem reset (t : Nat) :
    1+52*t≤key t ∧ key t+4≤1+52*(t+1) ∧
    Mast.west (backPhase t) (key t)=false ∧
    Mast.west (backPhase t) (key t+1)=true ∧
    Mast.west (backPhase t) (key t+2)=false := by
  have g := search ⟨t%14,by omega⟩
  dsimp only [key,backPhase] at g ⊢
  rw [Nat.mod_mod] at g
  exact ⟨by omega,by omega,
    (Mast.periodic (by omega) (by omega) (by omega)).trans g.2.1,
    (Mast.periodic (by omega) (by omega) (by omega)).trans g.2.2.1,
    (Mast.periodic (by omega) (by omega) (by omega)).trans g.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
