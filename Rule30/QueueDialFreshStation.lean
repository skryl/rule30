import Rule30.QueueDialFresh
import Rule30.QueueDialWakeTimer

/-! The first disagreement at entry identifies the test station. A local flag per boundary records whether a comparison there has succeeded since setup. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

variable (p : CTS.Program) (w : Word)

def seen (m : Nat) : Nat → Bool
  | 0 => false
  | s+1 => seen m s || (decide (Wake.seedTime p w≤s) && Wake.carry p w s m)

theorem prior (m s : Nat) :
    seen p w m s=false ↔
    ∀u,Wake.seedTime p w≤u → u<s → Wake.carry p w u m=false := by
  induction s with
  | zero => simp [seen]
  | succ s ih =>
    rw [seen,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨a,b⟩ u l g
      by_cases e : u=s
      · subst u
        rwa [decide_eq_true l,Bool.true_and] at b
      exact a u l (by omega)
    intro e
    refine ⟨fun u l g => e u l (by omega),?_⟩
    by_cases g : Wake.seedTime p w≤s
    · rw [e s g (by omega),Bool.and_false]
    rw [decide_eq_false g,Bool.false_and]

def station (s m : Nat) :=
  Wake.carry p w s m=true ∧ Wake.localBit p w s m=true

theorem unique (s m k : Nat) (l : Wake.size p w≤s)
    (a : station p w s m) (b : station p w s k) : m=k := by
  have order (i j : Nat) (e : station p w s i) (g : station p w s j) : j≤i := by
    apply Classical.byContradiction
    intro u
    have f := (Wake.correct p w s j l).1 g.1
    have r : Wake.carry p w s (i+1)=true :=
      (Wake.correct p w s (i+1) l).2 (fun c k => f c (by omega))
    rw [Wake.stage,e.2] at r
    simp at r
  exact Nat.le_antisymm (order k m b a) (order m k a b)

def index (n : Nat) := Chase.depth p w (Gauge.rank p w n+1)

theorem after (n : Nat) : Wake.mark p w n<index p w n := by
  apply Chase.increasing
  · cases n
    · simp only [Wake.before,Gauge.rank];omega
    simp only [Wake.before,Chase.rank,Gauge.rank];split <;> omega
  cases n
  · exact Nat.le_refl _
  simp only [Wake.before,Chase.rank,Gauge.rank];split <;> omega

theorem identify (n : Nat) :
    -↑(index p w n+1:Nat)=(meter p w).tap (Gauge.rank p w n+1) := by
  have g := Gauge.negative p w (Gauge.rank p w n+1) (by unfold Gauge.rank;omega)
  unfold index Chase.depth Skate.distance
  omega

theorem fresh (n : Nat) (e : flow p w n=[]) :
    let s := Gauge.age p w n
    let m := index p w n
    station p w s m ∧ seen p w m s=false ∧
      Wake.carry p w (s+Gauge.front p w n*2) m=true := by
  let j := Gauge.rank p w n
  let q := meter p w
  let m := index p w n
  let s := 2^(j+1)
  have eq : Gauge.front p w n*2=s := (Nat.pow_succ _ j).symm
  have rep : Gauge.age p w n=s := (standard p w n e).trans eq
  have x : -↑(m+1:Nat)=q.tap (j+1) := identify p w n
  have l : Wake.size p w≤s := rep ▸ Wake.entry p w n
  have h : Rightmost (q.row s) q.x (q.tap (j+1)) := q.change _
  have a : Wake.carry p w s m=true := (Wake.correct p w s m l).2
    fun i u => h.2 i (by omega)
  have f : Wake.localBit p w s m=true := by
    cases v : Wake.localBit p w s m
    · have b : Wake.carry p w s (m+1)=true := by rw [Wake.stage,a,v];rfl
      exact False.elim (h.1 ((Wake.correct p w _ _ l).1 b _ (by omega)))
    rfl
  dsimp only
  rw [rep,eq,prior]
  refine ⟨⟨a,f⟩,?_,?_⟩
  · intro u g b
    apply Bool.eq_false_iff.mpr
    intro y
    have t := (Wake.guard p w u m (Nat.le_trans (Wake.fits p w) g)).1 y
    have r := Cursor.exactBand q 0 u j
    rw [Nat.zero_add,q.zero] at r
    have gg := q.decrease j
    have k : s ∣ u := r.mp (fun i v w' => t i (by omega) w')
    have pos := (calibration p w n).1
    exact Nat.not_le_of_lt b (Nat.le_of_dvd (by omega) k)
  apply (Wake.correct p w _ _ (by omega)).2
  intro i b
  have r := q.periodic 0 (j+1) 2 i (by omega)
  rw [q.zero,Nat.zero_add,Nat.mul_two] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
