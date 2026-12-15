import Rule30.HiddenTileSirenField

/-! Every 14 ticks the field on all sites through 87 returns,
regardless of the initial bits to its east. The nine high ticks
used below are proved inside the ordinary orbit. -/
namespace Rule30.HiddenTile.Siren
open Restart (Matches pushStep nine)
open Ruler (frame)

def Ready (x : Row) := Matches x (field 0) 99

variable {x : Row}

theorem pin (x : Row) (t : Nat) (h : ∀ u : Nat, u<9 → run x (t+u) 87=true) :
    run x (t+9) 88=false := by
  obtain ⟨p,l,w⟩ := Restart.packed (run x t) 88 11
  have g (u : Nat) (hu : u≤9) : Strip (run x (t+u)) 88 (11-u) (Restart.advance p u) := by
    induction u with
    | zero => exact w
    | succ u ih =>
      rw [←Nat.add_assoc,show 11-(u+1)=11-u-1 by omega]
      exact pushStep (b:=87) (ih (by omega)) (h u (by omega))
  have f := (g 9 (by decide)).trim (m:=2) (by decide) (nine ⟨p,l⟩)
  exact f 0 (by decide)

theorem runs (a : Ready x) (t : Nat) : ∀ i, i≤87 → run x t i=field t i := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    cases t with
    | zero => exact fun i hi => a _ (by omega)
    | succ t =>
      intro i hi
      by_cases l : i<87
      · rw [moves _ _ l,run,step,step,ih t (by omega) _ (by omega),
          ih t (by omega) _ hi,ih t (by omega) _ (by omega)]
      rw [show i=87 by omega,run,step,(last t).2,
        show (87:Int)-1=86 by decide,show (87:Int)+1=88 by decide,
        ih t (by omega) 86 (by decide),ih t (by omega) 87 (by decide)]
      by_cases early : t%14<13
      · rw [(last t).1,decide_eq_true early]
        rfl
      have r := pin x (t-9) (by
        intro u hu
        rw [ih _ (by omega) _ (by decide),(last _).1,decide_eq_true (by omega)])
      rw [show t-9+9=t by omega] at r
      rw [r]

theorem reset (a : Ready x) : Ready (run x 14) := by
  intro i hi
  rw [runs a _ _ (by omega),same (s:=0) (by decide)]

theorem silent (a : Ready x) (t : Nat) : ¬Curtain.detector.fires (run x t) := by
  intro bad
  rw [Curtain.fires] at bad
  apply low ⟨t%14,by omega⟩
  intro i
  have z := bad (149+i.val) (by omega)
  rw [frame,show (-170:Int)-↑t+↑(149+i.val)+↑t= -21+↑i.val by omega,
    runs a _ _ (by omega),modulo t] at z
  exact z

theorem ring (a : Ready x) (t : Nat) (e : t%14=12) :
    Balance.detector.fires (run x t) := by
  rw [Balance.fires]
  intro i hi
  rw [frame,show (-12:Int)-↑t+↑i+↑t= -12+↑i by omega,
    runs a _ _ (by omega),same (s:=12) e]
  exact pulse ⟨i,hi⟩

theorem recurring (a : Ready x) (n : Nat) :
    Balance.detector.fires (run x (14*n+12)) := ring a _ (by omega)

end Rule30.HiddenTile.Siren
