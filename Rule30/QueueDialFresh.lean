import Rule30.QueueDialWakeWest
import Rule30.QueueDialChaseResult

/-! Two comparisons suffice for a fresh-return test at a single moving boundary. A high at entry must be its first return since setup. Another high after two front laps can then occur only on exhaustion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

/-- A single bit per boundary records whether a previous successful
comparison has occurred since the end of setup. -/
def newAt (m s : Nat) :=
  Wake.carry p w s m=true ∧
    ∀u,Wake.seedTime p w≤u → u<s → Wake.carry p w u m=false

def accepts (m s d : Nat) := newAt p w m s ∧ Wake.carry p w (s+d) m=true

theorem difference (m s d : Nat) (l : Wake.size p w≤s) (u : Wake.size p w≤d)
    (h : Wake.carry p w s m=true) (g : Wake.carry p w (s+d) m=true) :
    Wake.carry p w d m=true := by
  have a := (Wake.correct p w s m l).1 h
  have b := (Wake.correct p w (s+d) m (by omega)).1 g
  apply (Wake.correct p w d m u).2
  let q := meter p w
  change ∀j≥(-↑m:Int),q.row d j=q.x j
  intro j y
  have c := b j y
  change ∀i≥(-↑m:Int),q.row s i=q.x i at a
  change q.row (s+d) j=q.x j at c
  have k : frame q.x d=q.row d := by
    rw [←q.zero,Gong.relative q rfl,Nat.zero_add]
  rwa [←Gong.relative q rfl s d,Ruler.same a d j y,k] at c

theorem limit (m s d : Nat) (l : Wake.size p w≤s) (u : Wake.seedTime p w≤d)
    (h : accepts p w m s d) : s≤d := by
  apply Classical.byContradiction
  intro g
  have f := difference p w m s d l (Nat.le_trans (Wake.fits p w) u) h.1.1 h.2
  rw [h.1.2 d u (by omega)] at f
  contradiction

theorem calibration (n : Nat) :
    0<Wake.seedTime p w ∧ Wake.seedTime p w≤Gauge.front p w n*2 := by
  have a : 0<Gauge.scale p w := Nat.pow_pos (by decide)
  have b : Gauge.scale p w≤Gauge.front p w n :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  unfold Wake.seedTime
  omega

theorem standard (n : Nat) (h : flow p w n=[]) :
    Gauge.age p w n=Gauge.front p w n*2 := by
  rw [Gauge.age,Gong.release,h,body]
  rfl

theorem gap (n : Nat) (h : flow p w n≠[]) :
    Gauge.front p w n*2<Gauge.age p w n := by
  have f : 0<Gauge.front p w n := Nat.pow_pos (by decide)
  unfold Gauge.front at f ⊢
  rw [Gauge.age,Gong.release]
  apply Nat.mul_lt_mul_of_pos_left _ f
  cases e : flow p w n with
  | nil => contradiction
  | cons b v => rw [body];omega

theorem answer (n : Nat) :
    (∃m,0<m ∧ accepts p w m (Gauge.age p w n) (Gauge.front p w n*2)) ↔
      flow p w n=[] := by
  obtain ⟨pos,cal⟩ := calibration p w n
  constructor
  · rintro ⟨m,_,h⟩
    exact Classical.byContradiction fun g =>
      Nat.not_lt_of_le (limit p w _ _ _ (Wake.entry p w n) cal h) (gap p w n g)
  intro empty
  let j := Gauge.rank p w n
  let q := meter p w
  let m := (-q.tap j).toNat
  have neg : q.tap j<0 := Gauge.negative p w j (Nat.le_add_right _ _)
  have site : -↑m=q.tap j := by unfold m;omega
  have eq : Gauge.front p w n*2=2^(j+1) := (Nat.pow_succ _ j).symm
  have rep (s : Nat) (l : Wake.seedTime p w≤s) :
      Wake.carry p w s m=true ↔ Gauge.front p w n*2∣s := by
    rw [eq]
    exact Wake.atTap p w s m j (Nat.le_trans (Wake.fits p w) l) site
  rw [standard p w n empty]
  refine ⟨m,by unfold m;omega,⟨(rep _ cal).2 (Nat.dvd_refl _),?_⟩,
    (rep _ (by omega)).2 (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_refl _))⟩
  intro u l k
  exact Bool.eq_false_iff.mpr fun x =>
    Nat.not_le_of_lt k (Nat.le_of_dvd (by omega) ((rep _ l).1 x))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
