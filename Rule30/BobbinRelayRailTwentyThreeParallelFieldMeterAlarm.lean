import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The first illegal debit fires one physical pin, with no arithmetic
in the alarm schedule. A valid instruction reaches the next seam
after at least 45 pulses. The only way to arrive after 44 pulses
is to subtract one from an empty counter. Test the seam at 44.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def alarm (x : Row) (j : Nat) := Rule30.run x (540*j+537) (-279-260*↑j)

theorem edge (i : Nat) (op : Mode) (z : Bool) :
    ∃r, i+(29+delay op z)=44+r ∧ (r=0 ↔ ¬Legal i op z) := by
  refine ⟨i+(29+delay op z)-44,?_⟩
  cases op <;> cases z <;> simp [delay,Legal] <;> omega

theorem trigger {x s : Tape} {n i : Nat} {a b c : Bool} {op : Mode}
    (hn : 2≤n) (h : Running x n i c)
    (d : drop x n=prefixTape (command a b op) s) (v : Stable s) (p : s 0=false) :
    steps x 537 (n+800)=true ↔ ¬Legal i op (sum c a b) := by
  obtain ⟨r,l,g⟩ := edge i op (sum c a b)
  have w := transfer (execute c a b op) hn h d v
  rw [(shape _ _ _).2,l] at w
  have e : drop x (n+800)=s := by
    funext j
    change x (n+800+j)=s j
    rw [Nat.add_assoc]
    change drop x n (800+j)=s j
    rw [d,←(shape a b op).2,late]
  have t := w.pulses.split.1.stock e v
  have y := zeroBit w.delay ((congrFun t 0).trans p)
  rw [←steps_add] at y
  exact (congrArg (·=true) y).to_iff.trans (beq_iff_eq.trans g)

variable (a b : Bits) (f : Program) (c : Bool)

theorem hit (j : Nat) (h : Safe a b f c j) :
    alarm (row (tape a b f c)) j=true ↔
      ¬Legal (value a b f c j) (f j) (out c a b j) := by
  obtain ⟨p,t⟩ := position a b f c j h
  have z : supply a b f (j+1) 0=false := by
    rw [unpack]
    cases a (j+1) <;> rfl
  have e := trigger (by omega) p (t.trans (unpack _ _ _ _)) (steady _ _ _ _) z
  rw [←steps_add,←run_eq] at e
  simp only [atTime,Cascade.frame,Int.zero_add] at e
  rw [alarm,show (-279:Int)-260*↑j=↑(540*j+537:Nat)-↑(16+800*j+800:Nat) by omega]
  exact e

theorem silent (k : Nat) :
    (∀j<k,alarm (row (tape a b f c)) j=false) ↔ Safe a b f c k := by
  induction k with
  | zero => simp [Safe]
  | succ k ih =>
    constructor
    · intro h
      have g := ih.mp (fun j hj => h _ (by omega))
      intro j hj
      by_cases l : j=k
      · subst j
        apply Classical.byContradiction
        intro v
        exact Bool.false_ne_true ((h k (by omega)).symm.trans ((hit _ _ _ _ _ g).mpr v))
      exact g j (by omega)
    intro h j hj
    apply Bool.eq_false_iff.mpr
    intro v
    exact (hit _ _ _ _ _ (fun l hl => h l (by omega))).mp v (h j hj)

theorem first (j : Nat) :
    ((∀l<j,alarm (row (tape a b f c)) l=false) ∧ alarm (row (tape a b f c)) j=true) ↔
    (Safe a b f c j ∧ ¬Legal (value a b f c j) (f j) (out c a b j)) := by
  rw [silent]
  exact and_congr_right (hit a b f c j)

theorem infinite :
    (∀j,alarm (row (tape a b f c)) j=false) ↔ ∀j,Safe a b f c j := by
  constructor
  · intro h k
    exact (silent a b f c k).mp (fun j _ => h j)
  intro h j
  exact (silent a b f c (j+1)).mpr (h _) j (by omega)

end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
