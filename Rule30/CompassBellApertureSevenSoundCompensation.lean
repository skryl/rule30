import Rule30.CompassBellApertureSevenSoundReadback

/-! Two different diagnostics on the same moving ray. A single
early flip forces the new tap value at the common read. A finite
change below that flip can also preserve the receiving plate.
At the read itself the two modifications agree everywhere. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Later
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Tower.Sentry renaming flip → changeBit

def line (t : Nat) := Shell.base t 0+33-↑t
def alternate (x : Row) (t : Nat) :=
  Canal.Latch.fit (changeBit x (line t)) t (Shell.base t 0+32) (run x t)

variable {x : Row} {t u : Nat} {b : Bool}

private theorem flipAt (x : Row) (r : Int) : Rightmost (changeBit x r) x r := by
  constructor
  · rw [changeBit,Tower.trial,if_pos rfl];simp
  intro i h
  rw [changeBit,Tower.trial,if_neg (by omega)]

theorem changed (x : Row) (t u : Nat) :
    Rightmost (run (alternate x t) u) (run x u) (line t+↑u) := by
  have a : Rightmost (alternate x t) x (line t) := by
    have e (i : Int) (h : line t≤i) : alternate x t i=changeBit x (line t) i :=
      (Canal.Latch.fitted _ t (Shell.base t 0+32) _).2 0 (by omega) i
        (by unfold line at h;omega)
    exact ⟨fun g => (flipAt x _).1 ((e _ (Int.le_refl _)).symm.trans g),
      fun i l => (e i (by omega)).trans ((flipAt x _).2 i l)⟩
  exact a.after u

theorem lower (x : Row) (t : Nat) (i : Int) (h : i<Shell.base t 0+33) :
    run (alternate x t) t i=run x t i := by
  rw [alternate,(Canal.Latch.fitted _ _ _ _).1]
  change (if i≤Shell.base t 0+32 then run x t i else _)=_
  rw [if_pos (by omega)]

theorem final (x : Row) (t : Nat) :
    run (alternate x t) t=changeBit (run x t) (Shell.base t 0+33) := by
  have a := changed x t t
  rw [line,Int.sub_add_cancel] at a
  funext i
  rw [changeBit,Tower.trial]
  rcases Int.lt_trichotomy i (Shell.base t 0+33) with h|h|h
  · rw [if_neg (by omega),lower x t i h]
  · rw [h,if_pos rfl];exact Bool.eq_not_of_ne a.1
  rw [if_neg (by omega),a.2 _ h]

theorem other (h : Shell.At x t 0 b) : Shell.At (alternate x t) t 0 (!b) := by
  have g := Shell.same h.1 (lower x t)
  exact ⟨g.1,by rw [final,changeBit,Tower.trial,if_pos rfl,h.2]⟩

private theorem outside (h : Shell.At x t 0 b) (l : u≤t) :
    Canal.Lower (run x u) (41*↑u+205) 8 := by
  have g := Shell.shield h.1.1
  rw [show t=u+(t-u) by omega,run_add] at g
  have a := Canal.Latch.west g
  rw [show Landing.base (u+(t-u)) 0-41*↑(t-u:Nat)=41*↑u+205 by
    unfold Landing.base Canal.Latch.origin Canal.site Canal.Latch.distance;omega] at a
  exact a

theorem span (h : Shell.At x t 0 b) (l : u≤t) (i : Int)
    (e : run (alternate x t) u i≠run x u i) :
    line t+↑u-(40*↑(t-u:Nat)+115)<i ∧ i≤line t+↑u := by
  refine ⟨?_,Int.le_of_not_gt (fun g => e ((changed x t u).2 _ g))⟩
  apply Int.lt_of_not_ge
  intro g
  have d : line t+↑u-(40*↑(t-u:Nat)+115)=41*↑u+205 := by
    unfold line Shell.base Shell.distance Canal.site;omega
  rw [d] at g
  apply e
  rw [show i=41*↑u+205-↑(41*↑u+205-i).toNat by omega,
    outside (other h) l,outside h l]

theorem relay (x : Row) (l : u≤t) :
    let y := changeBit (run x u) (line t+↑u)
    let z := run (alternate x t) u
    ∀i≥Shell.base t 0+33,run y (t-u) i=run z (t-u) i := by
  let y := changeBit (run x u) (line t+↑u)
  have a : Rightmost (run y (t-u)) (run x t) (Shell.base t 0+33) := by
    have g := (flipAt (run x u) (line t+↑u)).after (t-u)
    rw [←run_add,Nat.add_sub_of_le l,show line t+↑u+↑(t-u:Nat)=Shell.base t 0+33 by
      unfold line;omega] at g
    exact g
  intro y z i h
  rw [show z=run (alternate x t) u from rfl,←run_add,Nat.add_sub_of_le l,final,changeBit,Tower.trial]
  split
  · rename_i e;rw [e];exact Bool.eq_not_of_ne a.1
  exact a.2 _ (by omega)

end Rule30.Watched.Control.Seven.Edge.Sound.Later
