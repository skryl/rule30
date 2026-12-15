import Rule30.CompassBellCrestTempoFieldCarryCantoVeto

/-! The stationary raw sample changes one tick after a selector edit or three ticks after a launch with the second edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


def lag (e : Bool) := if e then 1 else 3
def loss (r : Nat → Row) (t : Nat) := Ping.atSite r t≠Ping.atSite r (t-14)
def broken (r : Nat → Row) (t : Nat) :=
  period+14≤t ∧ loss r t ∧ ∀i,t-period≤i → i<t → ¬loss r i

variable {r : Nat → Row} {n t u k : Nat} {s : Bool}

theorem stable (h : Alto.Covered r n s) (p : Recur.anchor n+55≤t) :
    Ping.atSite r t=beat s (clock n t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show Recur.anchor n≤t by omega)
  rw [h.2.atSite,h.2.1.stable (by omega),clock,Nat.add_sub_cancel_left]

theorem cycle (h : Alto.Covered r n true) (k j : Nat) :
    Ping.atSite r (day n k+j)=beat true ((3+j)%14) := by
  have a := rises n k
  unfold origin at a
  rw [stable h (by omega),show clock n (day n k+j)=(3+j)%14 by
    have g := startPhase n k
    unfold clock Alto.phase at *;omega]

theorem initial (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    Ping.atSite (cut r (day n k) e) (day n k+1) = (!e) := by
  rw [Ping.atSite,cut,next]
  have d : view (firstRow r (day n k) e) (-8722) 2=(!e) := by
    rw [firstView]
    exact ((start (hot h k) e false).2 2 (by decide)).trans (by cases e <;> decide)
  exact d

theorem short (h : Alto.Covered r n true) (k : Nat) (e : Bool) (j : Nat)
    (a : 1≤j) (b : j≤17) :
    Ping.atSite (cut r (day n k) e) (day n k+1+j)=(sim e (!e) j).testBit 2 := by
  have q := (advance (hot h k) e (!e) b).2 2
    (Nat.lt_of_lt_of_le (by decide : 2<13) (safe e (!e) ⟨j,by omega⟩).1)
  rw [←past _ _ _ _ a] at q
  exact q

theorem same (h : Alto.Covered r n true) (k : Nat) (e : Bool) (p : t<day n k+lag e) :
    Ping.atSite (cut r (day n k) e) t=Ping.atSite r t := by
  by_cases g : t≤day n k
  · rw [Ping.atSite,cut,earlier _ _ _ g];rfl
  cases e
  · change t<day n k+3 at p
    rcases show t=day n k+1 ∨ t=day n k+2 by omega with rfl|rfl
    · rw [initial h,cycle h];rfl
    rw [cycle h,show day n k+2=day n k+1+1 by omega,short h _ _ _ (by decide) (by decide)]
    decide
  change t<day n k+1 at p;omega

theorem different (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    Ping.atSite (cut r (day n k) e) (day n k+lag e)≠Ping.atSite r (day n k+lag e) := by
  rw [cycle h]
  cases e
  · rw [show day n k+lag false=day n k+1+2 by rfl,short h _ _ _ (by decide) (by decide)]
    decide
  rw [show lag true=1 by rfl,initial h];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
