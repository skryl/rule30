import Rule30.BobbinCrossingDetector

/-! Each point on one ray controls the first alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def real (n : Nat) (a b : Bool) := run (row n a b)
def trial (n : Nat) (a b : Bool) (t : Nat) :=
  QueueVeto.Frontier.Trace.edit (row n a b) t (site n t)

theorem ray (l : s≤t) :
    Rightmost (trial n a b s t) (real n a b t) (site n t) := by
  have h : Rightmost (CyclicScan.Duet.change (real n a b s) (site n s) true)
      (real n a b s) (site n s) := by
    constructor
    · rw [CyclicScan.Duet.change.bit,Bool.xor_true];simp
    exact fun _ e => CyclicScan.Duet.change.other _ _ _ (by omega)
  have f := h.after (t-s)
  unfold real at f
  rw [←run_add,Nat.add_sub_of_le l,show site n s+↑(t-s)=site n t by
    rw [location,location];omega] at f
  rw [trial,QueueVeto.Frontier.Trace.edit,if_neg (by omega)]
  exact f

theorem rotated (l : s≤t) :
    Rightmost (view n (trial n a b s t) t) (view n (real n a b t) t) pin :=
  ⟨(ray l).1,fun _ e => (ray l).2 _ (by unfold site point;omega)⟩

theorem intact (n : Nat) (a b : Bool) (s : Nat) (h : t<due n) :
    ¬alarm.fires (trial n a b s t) := by
  by_cases l : t<s
  · rw [trial,QueueVeto.Frontier.Trace.edit,if_pos l]
    exact prior _ _ _ h
  have p := (ray (n:=n) (a:=a) (b:=b) (Nat.le_of_not_gt l)).2
  rw [fires,p 0 (by rw [location];omega),p 1 (by rw [location];omega),
    p 2 (by rw [location];omega),←fires]
  exact prior _ _ _ h

theorem reversed (a b : Bool) (h : s≤due n) :
    alarm.fires (trial n a b s (due n)) ↔ (a && b)=true := by
  have e := ray (a:=a) (b:=b) (n:=n) h
  rw [(geometry n).2.2] at e
  obtain ⟨d,u,v⟩ := finalCells n a b
  rw [fires,Bool.eq_not_of_ne e.1,e.2 1 (by decide),e.2 2 (by decide),real,d,u,v]
  simp

theorem firstAfter (h : s≤due n) : reports (trial n true true s) (due n) :=
  ⟨(reversed _ _ h).mpr rfl,fun _ l => intact _ _ _ _ l⟩

theorem decision (n : Nat) (a b : Bool) :
    (alarm.eventually (row n a b) ↔ (a && b)=false) ∧
    ((a && b)=false → reports (real n a b) (due n)) ∧
    ((a && b)=true → ∀ t,¬alarm.fires (real n a b t)) := by
  have low (h : (a && b)=false) : reports (real n a b) (due n) := by
    obtain ⟨d,e⟩ := finalCells n a b
    exact ⟨(fires _).mpr ⟨d.trans h,e⟩,fun _ l => prior _ _ _ l⟩
  have high (h : (a && b)=true) : ∀ t,¬alarm.fires (real n a b t) := by
    rw [Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := h
    exact quiet _
  refine ⟨⟨?_,fun h => ⟨_,(low h).1⟩⟩,low,high⟩
  rintro ⟨t,g⟩
  cases h : a && b
  · rfl
  exact False.elim (high h _ g)

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
