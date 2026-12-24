import Rule30.QueueDialWakeRead

/-! A finite pulse count replaces the multiplying front gauge. Before
loading, the first search starts after one initial rear span. Later
searches obtain their timer from the immediately preceding contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
open Ruler (frame)
local notation "unitClock" => Portico.unit
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def factor : Option Bool → Nat
  | none => 1
  | some true => 2
  | some false => 4

variable (p : CTS.Program) (w : Word)

def ring (m s d : Nat) :=
  0<d ∧ carry p w (s+d) (m+1)=true ∧ ∀k,0<k → k<d → carry p w (s+k) (m+1)≠true

def wait (m s : Nat) : Nat → Nat → Prop
  | 0,d => d=0
  | k+1,d => ∃u v,ring p w m s u ∧ wait m (s+u) k v ∧ d=u+v

theorem one (m s d : Nat) (l : size p w≤s) :
    ring p w m s d ↔ Cursor.first (unitClock p w).d (-↑(m+1:Nat))
      ((unitClock p w).row s) (unitClock p w).x d := by
  have a (u : Nat) := guard p w (s+u) (m+1) (by omega)
  simp only [ring,Cursor.first,Gong.relative (unitClock p w) rfl,a,ne_eq]

theorem counted (m s k d : Nat) (l : size p w≤s) :
    wait p w m s k d ↔ Cursor.beats (unitClock p w).d (-↑(m+1:Nat))
      ((unitClock p w).row s) (unitClock p w).x k d := by
  induction k generalizing d s with
  | zero => rfl
  | succ k ih =>
    have a (u v : Nat) := ih (s+u) v (by omega)
    simp only [wait,Cursor.beats,Gong.relative (unitClock p w) rfl,a,one p w m s _ l]

def last : Nat → Option Bool
  | 0 => none
  | n+1 => some ((flow p w n).headD false)

def before : Nat → Nat
  | 0 => Bearing.level p w
  | n+1 => Chase.rank (Gauge.rank p w n) ((flow p w n).headD false)

def mark (n : Nat) := Chase.depth p w (before p w n)

theorem saved (n : Nat) : mark p w (n+1)=point p w n := rfl

theorem older (n : Nat) : mark p w n < point p w n := by
  apply Chase.increasing
  · cases n <;> simp only [before,Chase.rank,Gauge.rank]
    · split <;> omega
    split <;> split <;> omega
  cases n
  · exact Nat.le_refl _
  simp only [before,Chase.rank,Gauge.rank]
  split <;> omega

theorem address (n : Nat) :
    -↑(mark p w n+1:Nat)=(unitClock p w).tap (before p w n) := by
  have e : Bearing.level p w≤before p w n := by
    cases n
    · exact Nat.le_refl _
    simp only [before,Chase.rank,Gauge.rank]
    split <;> omega
  have g := Gauge.negative p w _ e
  unfold mark Chase.depth Skate.distance
  omega

theorem units (n : Nat) :
    2^(before p w n+1) * factor (last p w n)=Gauge.front p w n*2 := by
  cases n with
  | zero => simp [before,last,factor,Gauge.front,Gauge.rank,Nat.pow_succ]
  | succ n =>
    have r : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
    rw [before,last,Gauge.front,r]
    cases (flow p w n).headD false
    · change 2^(Gauge.rank p w n+2)*4=2^(Gauge.rank p w n+3)*2
      rw [Nat.pow_succ _ (Gauge.rank p w n+2)];omega
    rfl

theorem aligned (n : Nat) : 2^(before p w n+1) ∣ Gauge.age p w n := by
  have h : 2 ∣ (body (flow p w n)+2) := by
    cases flow p w n with
    | nil => decide
    | cons b v => rw [body];omega
  obtain ⟨d,e⟩ := h
  rw [Gauge.age,Gong.release,e,←Nat.mul_assoc,←Gauge.front,←units]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _

/-- Each group of one, two or four pulses takes exactly two front
widths. The count depends only on startup or the last head bit. -/
theorem pace (n s k d : Nat) (l : size p w≤s) (u : 2^(before p w n+1) ∣ s) :
    wait p w (mark p w n) s (factor (last p w n)*k) d ↔ d=Gauge.front p w n*(2*k) := by
  rw [counted p w _ _ _ _ l,address,Cursor.pulses (unitClock p w) rfl _ _ _ _ u,
    ←Nat.mul_assoc,units,Nat.mul_assoc]

theorem stroke (n t k d : Nat) :
    wait p w (mark p w n) (Gauge.age p w n+Gauge.front p w n*(2*t))
      (factor (last p w n)*k) d ↔ d=Gauge.front p w n*(2*k) := by
  apply pace
  · exact Nat.le_trans (entry p w n) (Nat.le_add_right ..)
  apply Nat.dvd_add (aligned p w n)
  rw [←Nat.mul_assoc,←units]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
