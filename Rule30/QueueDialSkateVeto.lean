import Rule30.QueueDialSkatePath

/-! Both travelling probes fit before the next release. Differential checks on their first physical sample force opposite decisions without changing their launch dates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
theorem seam {x : Row} {i : Int} {h : Nat} (l : 0<h) (a : i< -1)
    (g : seek (-1) x rail i) (e : frame x (h*2) (-1)=rail (-1)) (c : Bool) :
    let y := frame (Gauge.change x) (h*2)
    (race (h*2) x y c ↔ c=true) ∧ (race (h*2) (Gauge.change x) y c ↔ c=false) := by
  intro y
  have r : y (-1)≠rail (-1) := by rw [←e];exact Gauge.seam _ _
  have m : Gauge.change x (-1)≠rail (-1) := by
    have b := g.2.2 _ a (Int.le_refl _)
    simp [Gauge.change,Flare.Copy.flip,b]
  have f := (Gauge.immediate r _).mpr rfl
  have k := (Gauge.immediate m _).mpr rfl
  rw [race_order g f (by omega),race_order k f (by omega)]
  simp [a]

theorem override (p : CTS.Program) (w : Word) (j : Nat) (l : Bearing.level p w≤j+1)
    (b : Bool) (v : Word) (c : Bool) :
    let x := (unitClock p w).row (release (j+1) (b::v)+2^(j+1)*4)
    let h := 2^(j+1)
    let y := frame (Gauge.change x) (h*2)
    (race (h*2) x y c ↔ c=true) ∧ (race (h*2) (Gauge.change x) y c ↔ c=false) := by
  let q := unitClock p w
  have g (k : Nat) (h : j+1<k) : q.tap k< -1 := by
    have f : q.tap (j+1)<0 := Gauge.negative p w _ l
    have u := q.decreasing h
    omega
  apply seam (Nat.two_pow_pos _) (g (Cursor.atFour j b) (by cases b <;> simp [Cursor.atFour]))
    ((Gauge.witness p w j l b v _ 0).1.mpr rfl)
  rw [Gong.relative q rfl,Nat.add_assoc,show 2^(j+1)*4+2^(j+1)*2=2^(j+1)*6 by omega]
  exact ((Gauge.witness p w j l b v 0 _).2.mpr rfl).2.2 _
    (g (Cursor.atSix j b) (by cases b <;> simp [Cursor.atSix])) (Int.le_refl _)

variable (p : CTS.Program) (w : Word) (n : Nat) (live : flow p w n≠[])
include live

theorem intervention (c : Bool) :
    let x := frame (Gauge.root p w) (Gauge.age p w n+Gauge.front p w n*4)
    let h := Gauge.front p w n
    let y := frame (Gauge.change x) (h*2)
    (race (h*2) x y c ↔ c=true) ∧ (race (h*2) (Gauge.change x) y c ↔ c=false) := by
  have f := Cursor.starts p w
  let j := Cursor.initial p w+3*n
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  rw [Gauge.member,Gauge.age,Gauge.front,r]
  cases y : flow p w n with
  | nil => exact False.elim (live y)
  | cons b v => exact override p w _ (by unfold j;omega) b v c

theorem duration : Gauge.age p w n+Gauge.front p w n*8≤Gauge.age p w (n+1) := by
  cases e : flow p w n with
  | nil => exact False.elim (live e)
  | cons b v =>
    have a : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
    rw [Gauge.age,Gauge.age,e,ForwardLoom.Spur.Walker.symbols p w n b v e,a,Gauge.front]
    apply Nat.le_trans _ (show release (Gauge.rank p w n+3) v≤
        release (Gauge.rank p w n+3) (v++production p (3*n) b) from by
      rw [release,release,Queue.append];exact Nat.mul_le_mul_left _ (by omega))
    rw [←Gauge.gap (Gauge.rank p w n) b v]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by cases b <;> decide)) _

theorem contained (m : Nat) (k : m<2*(Gauge.front p w n*2)) :
    let a := 1+Gauge.age p w n
    let h := Gauge.front p w n
    a+h*4+m/2<a+h*6 ∧ a+h*6+m/2<1+Gauge.age p w (n+1) := by
  have := duration p w n live
  dsimp only;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
