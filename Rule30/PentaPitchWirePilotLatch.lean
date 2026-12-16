import Rule30.PentaPitchWirePilotRead
import Rule30.PentaPitchWireLoad

/-! A pin disables itself permanently after its second contact. One
auxiliary spent bit per pin suffices to reject all later returns. -/
namespace Rule30.Penta.Pitch.Wire.Pilot
set_option Elab.async false
set_option maxRecDepth 4096


def anchor (i : Int) := decide (i≤ -1 ∧ (-1-i)%18=0)

theorem anchors (i : Int) : anchor i=true ↔ ∃k,i=pin k := by
  rw [anchor,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨(-1-i).toNat/18,by unfold pin;omega⟩
  rintro ⟨k,rfl⟩
  unfold pin;omega

structure Clock where
  row : Row
  spent : Row

def start : Clock := ⟨seed,fun _ => false⟩
def pulse (s : Clock) (i : Int) (late : Bool) :=
  anchor i && !s.spent i && word s.row i late
def move (s : Clock) : Clock :=
  ⟨step s.row,fun i => s.spent i || pulse s i true⟩
def clock : Nat → Clock
  | 0 => start
  | t+1 => move (clock t)

theorem pureRow (t : Nat) : (clock t).row=run seed t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [clock,move,ih,run]

theorem used (k t : Nat) : (clock t).spent (pin k)=decide (39*k+8<t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := first true k
    change word (run seed (39*k+8)) (pin k) true=true ∧
      ∀u,u<39*k+8 → word (run seed u) (pin k) true=false at h
    have e := (anchors _).mpr ⟨k,rfl⟩
    simp only [clock,move,pulse,ih,pureRow,e]
    by_cases b : t<39*k+8
    · simp [h.2 t b,show ¬39*k+8<t+1 by omega,show ¬39*k+8<t by omega]
    by_cases a : 39*k+8<t
    · simp [a,show 39*k+8<t+1 by omega]
    rw [show t=39*k+8 by omega]
    simp [h.1]

theorem pinPulse (k t : Nat) (late : Bool) :
    pulse (clock t) (pin k) late=true ↔ t=39*k+wait late := by
  have e := (anchors _).mpr ⟨k,rfl⟩
  rw [pulse,e,used,pureRow]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,true_and]
  obtain ⟨h,g⟩ := first late k
  constructor
  · rintro ⟨a,b⟩
    by_cases z : t<39*k+wait late
    · rw [g t z] at b;contradiction
    cases late with
    | true => unfold wait at *;simp at *;omega
    | false =>
      change ¬t<39*k+0 at z
      change t=39*k+0
      by_cases u : t=39*k+0
      · exact u
      obtain ⟨r,v,w,h⟩ : ∃r,t=39*k+r ∧ r≤8 ∧ 0<r := ⟨t-39*k,by omega,by omega,by omega⟩
      rw [v,middle k r w h] at b;contradiction
  rintro rfl
  exact ⟨by cases late <;> simp [wait] <;> omega,h⟩

theorem exactly (t : Nat) (i : Int) (late : Bool) :
    pulse (clock t) i late=true ↔ ∃k,t=39*k+wait late ∧ i=pin k := by
  constructor
  · intro e
    have a := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp e).1).1
    obtain ⟨k,rfl⟩ := (anchors _).mp a
    exact ⟨k,(pinPulse k t late).mp e,rfl⟩
  rintro ⟨k,a,rfl⟩
  exact (pinPulse k t late).mpr a

end Rule30.Penta.Pitch.Wire.Pilot
