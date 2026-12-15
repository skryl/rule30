import Rule30.CompassBellApertureSevenHarborGate

/-!
One report window is the first thirteen ticks, the pre-edit reading,
then the next tick. The diagnostic switch acts only after reading.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor
open Spring (Controls expect swap unedited replace)

def Ready (s : Row) (b : Bool) := ∃ x, accept b x ∧ s=build (rail 0) x

def seed (b : Bool) := build (rail 0) (if b then 42 else 54)
def due (n : Nat) := 15*n+13
def probe (s : Row) := run s 13 3
def out (s : Row) (n : Nat) := run s (due n) 3
def readAt (s : Row) (e : Bool) (j : Nat) : Row :=
  if j=14 then step (replace e (run s 13) 3) else run s j

def block (s : Row) (v : Controls) : Nat → Row
  | 0 => s
  | n+1 => run (replace (v n) (run (block s v n) 13) 3) 2

theorem start (b : Bool) : Ready (seed b) b := by
  refine ⟨_,?_,rfl⟩
  unfold accept;cases b <;> decide +kernel

variable {s : Row} {b : Bool}

theorem Ready.visit (h : Ready s b) (e : Bool) :
    probe s=b ∧
    (∀ j<15,detector.fires (readAt s e j) ↔ j=13 ∧ b=true) ∧
    Ready (run (replace e (run s 13) 3) 2) (Twist.next swap (b ^^ e)) := by
  obtain ⟨x,a,rfl⟩ := h
  obtain ⟨l,u,v,w,r⟩ := cycle a
  let y := Motion.result (advance 0 13) x
  obtain ⟨m,q⟩ := walk l
  change run _ 13=build (rail 13) y at m
  have k := move 13 (toggle e y) (by simp [show clock 13=true by decide])
  have d := move 14 (tick true (toggle e y)) (by simp [show clock 14=true by decide])
  change step _=build (rail 14) (tick true (toggle e y)) at k
  change step _=build (rail 15) (tick true (tick true (toggle e y))) at d
  refine ⟨by rw [probe,m];exact w,?_,?_⟩
  · intro j hj
    rcases Nat.lt_trichotomy j 13 with z|z|z
    · obtain ⟨p,g⟩ := q j z
      rw [readAt,if_neg (by omega),g,when]
      simp [show j%15≠13 by omega,show j≠13 by omega]
    · subst j
      rw [readAt,if_neg (by decide),m,when,u,v,w]
      simp
    rw [show j=14 by omega,readAt,if_pos rfl,m,change,k,when]
    simp
  rw [m,change,run,run,run,k,d,period 0]
  exact ⟨_,by rw [show Twist.next swap (b ^^ e)= !(b ^^ e) by cases b <;> cases e <;> rfl];exact r e,rfl⟩

theorem Ready.all (h : Ready s b) (v : Controls) (n : Nat) :
    Ready (block s v n) (expect swap b v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.visit (v n)).2.2

theorem normal (s : Row) (n : Nat) : block s unedited n=run s (15*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,replace,if_neg (by simp [unedited]),ih,←run_add,←run_add,
      show 15*n+13+2=15*(n+1) by omega]

theorem Ready.output (h : Ready s b) (n : Nat) :
    out s n=expect swap b unedited n := by
  rw [out,due,run_add,←normal]
  exact ((h.all unedited n).visit false).1

theorem Ready.window (h : Ready s b) (n j : Nat) (hj : j<15) :
    detector.fires (run s (15*n+j)) ↔ j=13 ∧ out s n=true := by
  have k := ((h.all unedited n).visit false).2.1 j hj
  rw [normal,readAt,replace,if_neg (show ¬false=true by decide)] at k
  rw [run_add,h.output]
  split at k
  · subst j;exact k
  exact k

theorem Ready.every (h : Ready s b) (t : Nat) :
    detector.fires (run s t) ↔ ∃ n,t=due n ∧ out s n=true := by
  constructor
  · intro f
    have a := h.window (t/15) (t%15) (by omega)
    rw [show 15*(t/15)+t%15=t by omega] at a
    obtain ⟨u,v⟩ := a.mp f
    exact ⟨_,by unfold due;omega,v⟩
  rintro ⟨n,rfl,v⟩
  exact (h.window n 13 (by decide)).mpr ⟨rfl,v⟩

theorem Ready.turn (h : Ready s b) (n : Nat) :
    out s (n+1)= !(out s n) := by
  rw [h.output,h.output,expect]
  cases expect swap b unedited n <;> rfl

end Rule30.Watched.Control.Seven.Edge.Harbor
