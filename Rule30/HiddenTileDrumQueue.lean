import Rule30.HiddenTileDrumFlip
import Rule30.WatchHeadCanalAgeRun

/-! A direct generated Queue head is too late for its tap to be
the active opening on Drum. This allows arbitrary earlier edge
positions, any calibration of the Fast clock, and either header. -/
namespace Rule30.HiddenTile.Drum
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age (Run current)

variable {k u : Nat} {w v : Word} {p : CTS.Program} {c : Fast.Clock} {a : Path}

theorem reversal (c : Fast.Clock) (j : Nat) :
    Reverses c.x (c.tap j) (c.P*2^j) := by
  intro t
  change Ruler.frame c.x (t+c.P*2^j) _≠Ruler.frame c.x t _
  rw [Nat.add_comm,Ruler.add]
  exact (Ruler.front (c.change j) t).1

theorem scale (c : Fast.Clock) {k : Nat} (h : 0<k) :
    c.P*2^(3*k)=8 ∨ 16≤c.P*2^(3*k) := by
  by_cases g : k=1
  · rw [g,show (2:Nat)^(3*1)=8 by decide]
    have := c.positive
    omega
  have z : 2^4≤2^(3*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have y := Nat.le_mul_of_pos_left (2^(3*k)) c.positive
  exact Or.inr (by omega)

theorem bodyLower (v : Word) : 2^(3*v.length)≤2*body v+1 := by
  induction v with
  | nil => decide
  | cons b v ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,body]
    omega

theorem age (e : launch 0 w+u=launch (3*k) (true::v)) (l : w.length≤k) :
    2*2^(3*k)+4*2^(3*(k+v.length))≤u := by
  have left : launch 0 w≤2^(3*k) := by
    rw [formula,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (bounded w) (Nat.pow_le_pow_right (by decide) (by omega))
  have d : 3+4*2^(3*v.length)≤body (true::v)+1 := by
    have z := bodyLower v
    rw [body,show Bool.toNat true=1 by rfl]
    omega
  have z := Nat.mul_le_mul_left (2^(3*k)) d
  rw [←formula,←e,Nat.mul_add,Nat.mul_left_comm _ 4] at z
  rw [Nat.mul_add,Nat.pow_add]
  omega

theorem generated (g : Run p c 0 k u) (e : c.E=launch 0 w) (k1 : 0<k)
    (l : w.length≤k) (b : current p w k=true::v) (h : Until c.x a (c.P*u)) :
    (↑(a (c.P*u)):Int)-↑(c.P*u)<c.tap (3*(k+v.length)+1) := by
  apply Int.lt_of_not_ge
  intro east
  have z := h.flip (reversal c _) east
  rw [Nat.pow_succ,←Nat.mul_assoc] at z
  have a0 := g.edge e
  unfold Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.edge at a0
  rw [b] at a0
  have y := Nat.mul_le_mul_left c.P (age a0 l)
  rw [Nat.mul_add,Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 4] at y
  have u1 := scale c k1
  have u2 := scale c (k:=k+v.length) (by omega)
  omega

theorem gap (c : Fast.Clock) (j r : Nat) :
    c.tap (j+r)+↑r≤c.tap j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have z := c.decrease (j+r)
    rw [←Nat.add_assoc]
    omega

theorem width (g : Run p c 0 k u) (e : c.E=launch 0 w) (k1 : 0<k)
    (l : w.length≤k) (b : current p w k=true::v) (h : Until c.x a (c.P*u)) :
    (↑(a (c.P*u)):Int)+3*↑v.length<c.tap (3*k+1)+↑(c.P*u) := by
  have z := generated g e k1 l b h
  have d := gap c (3*k+1) (3*v.length)
  rw [show 3*k+1+3*v.length=3*(k+v.length)+1 by omega] at d
  omega

theorem lag {d : Nat} {y : Row} (g : Run p c 0 k u) (e : c.E=launch 0 w) (k1 : 0<k)
    (l : w.length≤k) (b : current p w k=true::v) (h : Until c.x a (c.P*u+d))
    (agree : ∀ i<c.tap (3*k+1)+↑(c.P*u), y i=run c.x (c.P*u) i)
    (changed : run y d (a (c.P*u+d))≠run c.x (c.P*u+d) (a (c.P*u+d))) :
    3*v.length<2*d := by
  have y0 : Until c.x a (c.P*u) := ⟨h.1,fun i q => h.2 i (by omega)⟩
  have z := width g e k1 l b y0
  have r := h.distance (s:=c.P*u) (by omega)
  apply Nat.lt_of_not_ge
  intro quick
  apply changed
  rw [run_add]
  exact light_cone (fun i _ hi => agree i (by omega))

end Rule30.HiddenTile.Drum
