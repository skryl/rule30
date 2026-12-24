import Rule30.QueueDialWakeTimer

/-! A single span of the rear gauge sets the timeout. On a live
command the finite pulse count always finishes strictly before that
deadline, and on exhaustion it cannot finish. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
local notation "unitClock" => Portico.unit
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

theorem install (m : Nat) :
    encounter p w (Gauge.scale p w) 0 m ↔ m=mark p w 0 := by
  let q := unitClock p w
  let j := Bearing.level p w
  have g := q.change j
  have h := Gauge.negative p w j (Nat.le_refl _)
  have e := (Gauge.localize p w (q.row (2^j)) _ h
    ((Cursor.found q _ g _).mpr rfl) _).mpr rfl
  have f := Skate.encounter _ _ e
  change Skate.probe (field p w (Gauge.scale p w)) (mark p w 0)=true ∧
    ∀i<mark p w 0,Skate.probe (field p w (Gauge.scale p w)) i=false at f
  constructor
  · rintro ⟨_,c,k⟩
    rcases Nat.lt_trichotomy m (mark p w 0) with l|l|l
    · exact False.elim (Bool.false_ne_true ((f.2 m l).symm.trans c))
    · exact l
    exact False.elim (Bool.false_ne_true ((k _ (by omega) l).symm.trans f.1))
  rintro rfl
  exact ⟨by omega,f.1,fun i _ l => f.2 i l⟩

theorem inherited (n m : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    encounter p w (Gauge.age p w n+Gauge.front p w n*4) (mark p w n/2) m ↔
      m=point p w n := by
  have g := (first p w n (point p w n) b v e).mpr rfl
  have h : Chase.base p w n≤mark p w n/2 := by
    cases n
    · exact Nat.zero_le _
    exact Nat.le_refl _
  have u := older p w n
  constructor
  · rintro ⟨a,c,f⟩
    rcases Nat.lt_trichotomy m (point p w n) with l|l|l
    · exact False.elim (Bool.false_ne_true ((g.2.2 m (by omega) l).symm.trans c))
    · exact l
    exact False.elim (Bool.false_ne_true ((f _ (by omega) l).symm.trans g.2.1))
  rintro rfl
  exact ⟨by omega,g.2.1,fun i f => g.2.2 i (by omega)⟩

def window (s m : Nat) (old : Option Bool) (r d : Nat) :=
  d<r ∧ wait p w m s (factor old*2) d

def timeout (s m : Nat) (old : Option Bool) (r : Nat) :=
  ¬∃d,window p w s m old r d

theorem budget (n : Nat) : Gauge.front p w n*4<Gauge.rear p w n ↔ flow p w n≠[] := by
  have a := Chase.positive p w n
  cases f : flow p w n with
  | nil =>
    rw [Gauge.rear,f,List.length_nil,Nat.mul_zero,Nat.add_zero,←Gauge.front]
    simp;omega
  | cons b v =>
    have g : Gauge.front p w n*8≤Gauge.rear p w n := by
      rw [Gauge.front,Gauge.rear,f,List.length_cons,show (8:Nat)=2^3 from rfl,←Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simp;omega

theorem allowed (n d : Nat) :
    window p w (Gauge.age p w n) (mark p w n) (last p w n) (Gauge.rear p w n) d ↔
      flow p w n≠[] ∧ d=Gauge.front p w n*4 := by
  have h := stroke p w n 0 2 d
  simp only [Nat.mul_zero,Nat.add_zero] at h
  rw [window,h,←budget]
  omega

theorem expired (n : Nat) :
    timeout p w (Gauge.age p w n) (mark p w n) (last p w n) (Gauge.rear p w n) ↔
      flow p w n=[] := by
  simp [timeout,allowed]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
