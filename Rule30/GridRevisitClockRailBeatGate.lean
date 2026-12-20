import Rule30.GridRevisitClockRailBeatIdle
import Rule30.HiddenTileRestartInverse

/-!
Stop the stationary clock without producing a stray 101. The patch
to the west depends only on the cutoff, and thus can be prepared
without knowing the program or its result. A report early enough
survives unchanged on the ordinary row.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Gate
open HiddenTile (Strip)
open HiddenTile.Restart (Past Bar under realized)
open Ruler (frame)
open Switch (blank field)
set_option Elab.async false
set_option maxHeartbeats 3400000

variable {y : Row} {t r : Nat} {i : Int}

def wall : Row := fun j => decide (j%2=0)
def drive (r t : Nat) :=
  (field t (↑t-↑r)).toNat+2*(field t (↑t-↑r+1)).toNat
def close (r : Nat) (y : Row) : Row := fun i =>
  if i< -↑r then under (drive r) 0 r wall i else y i

structure Quiet (y : Row) (r : Nat) : Prop where
  west : ∀j : Int,j≤0 → y j=Switch.blank j
  clock : ∀t,t≤r → Rule30.run y t 0=normal (8+t)
  high : normal (8+r)=true

theorem exterior (y : Row) (r : Nat) : Past (close r y) (-4*↑r) := by
  have a : Past wall 0 := fun _ _ => rfl
  intro i h
  rw [close,if_pos (by omega)]
  exact a.underneath (j:=0) (by omega) (drive r) r i (by omega)

theorem front (h : ↑t-↑r≤i) : Rule30.run (close r y) t i=Rule30.run y t i := by
  apply light_cone
  intro j l _
  exact if_neg (by omega)

theorem pass (g : Meter.First y t) (h : t+2≤r) : Meter.First (close r y) t := by
  constructor
  · simpa only [sees,hit,front (r:=r) (i:=0) (t:=t) (by omega),
      front (r:=r) (i:=0) (t:=t+1) (by omega),front (r:=r) (i:=0) (t:=t+2) (by omega)] using g.1
  intro u l
  simpa only [sees,hit,front (r:=r) (i:=0) (t:=u) (by omega),
    front (r:=r) (i:=0) (t:=u+1) (by omega),front (r:=r) (i:=0) (t:=u+2) (by omega)] using g.2 u l

theorem Quiet.same (h : Quiet y r) (l : t≤r) (a : i≤0) :
    Rule30.run y t i=field t i := by
  rw [←Switch.runBlank]
  induction t generalizing i with
  | zero => exact h.west _ a
  | succ t ih =>
    by_cases z:i=0
    · rw [z,h.clock _ l,Switch.steady]
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih (by omega) (i:=i-1) (by omega),ih (by omega) (i:=i) a,ih (by omega) (i:=i+1) (by omega)]

theorem Quiet.pair (h : Quiet y r) (l : t<r) :
    Strip (frame (close r y) t) (-↑r) 2 (drive r t) := by
  intro j u
  rw [frame,front (by omega),h.same (by omega) (by omega),drive]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [show -↑r+↑(0:Nat)+(↑t:Int)=↑t-↑r by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑r+↑(1:Nat)+(↑t:Int)=↑t-↑r+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem Quiet.ends (h : Quiet y r) : Past (Rule30.run (close r y) r) 1 := by
  intro j l
  by_cases a : j=0
  · rw [a,front (by omega),h.clock _ (by omega),h.high];decide
  have z := realized (t:=0) (j:=0) (d:=r) (x:=close r y) (c:=drive r) (y:=wall)
    (fun i l => if_pos (by omega)) (fun k l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact h.pair l) j (by omega)
  rwa [Nat.zero_add] at z

theorem Quiet.fixed (h : Quiet y r) (l : r≤t) : Rule30.run (close r y) t 0=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (Rule30.run (close r y) r) 0 (-↑u) 0 := fun j _ a=>h.ends j (by omega)
  rw [run_add]
  simpa only [Nat.zero_add] using b.move (by decide) u 0 (by omega) (by omega)

theorem Quiet.never (h : Quiet y r) (t : Nat) : ¬sees (close r y) t := by
  simp only [sees,hit]
  by_cases e : t+2≤r
  · rw [front (by omega),front (by omega),front (by omega),
      h.clock _ (by omega),h.clock _ (by omega),h.clock _ e,←Nat.add_assoc _ t 1,←Nat.add_assoc _ t 2]
    exact silent _
  intro g
  exact Bool.noConfusion ((h.fixed (t:=t+1) (by omega)).symm.trans g.2.1)

end Rule30.Grid.Revisit.ClockRail.Beat.Gate
