import Rule30.QueueDialWakeWest

/-! The probe advances on the same delayed diagonal as the carry.
When the first unequal side is reached, it follows that ray east.
The echo test uses the same Flare phase at the same moving station. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
open Ruler (frame)
local notation "unitClock" => Portico.unit
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def point (n : Nat) :=
  Chase.depth p w (Chase.rank (Gauge.rank p w n) ((flow p w n).headD false))

theorem stopped (n : Nat) : Chase.base p w (n+1)=point p w n/2 := rfl

theorem safe (n : Nat) : 2*Chase.base p w n≤point p w n := Chase.safe ..

theorem advances (n : Nat) : point p w n/2<point p w (n+1)/2 := by
  let j := Chase.rank (Gauge.rank p w n) ((flow p w n).headD false)
  let k := Chase.rank (Gauge.rank p w (n+1)) ((flow p w (n+1)).headD false)
  have g : Bearing.level p w≤j := by unfold j Chase.rank Gauge.rank;split <;> omega
  have h : j+1<k := by unfold j k Chase.rank Gauge.rank;split <;> split <;> omega
  have e := Chase.increasing p w (show j<j+1 by omega) g
  have a := Chase.increasing p w h (by omega)
  change Chase.depth p w j/2<Chase.depth p w k/2
  omega

theorem pin (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    -↑(point p w n+1:Nat)=(unitClock p w).tap (Chase.rank (Gauge.rank p w n) b) := by
  have h := Gauge.negative p w (Chase.rank (Gauge.rank p w n) b) (by
    unfold Gauge.rank Chase.rank;split <;> omega)
  unfold point
  rw [e,show (b::v).headD false=b from rfl]
  unfold Chase.depth Skate.distance
  omega

def encounter (s z m : Nat) :=
  2*z≤m ∧ localBit p w s m=true ∧ ∀k,2*z≤k → k<m → localBit p w s k=false

theorem launch (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    Cursor.seek (-1)
      (field p w (Gauge.age p w n+Gauge.front p w n*4))
      Gauge.rail ((unitClock p w).tap (Chase.rank (Gauge.rank p w n) b)) := by
  let j := Cursor.initial p w+3*n
  have u := Cursor.starts p w
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  have l : Bearing.level p w≤j+1 := by unfold j;omega
  rw [field,←Gong.relative (unitClock p w) rfl,Gauge.age,Gauge.front,r,e]
  exact Chase.four p w j l b v

theorem first (n m : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    encounter p w (Gauge.age p w n+Gauge.front p w n*4) (Chase.base p w n) m ↔
      m=point p w n := by
  have f := Skate.encounter _ _ (launch p w n b v e)
  have q : Skate.distance ((unitClock p w).tap (Chase.rank (Gauge.rank p w n) b))=
      point p w n := by rw [point,e];rfl
  rw [q] at f
  constructor
  · rintro ⟨h,c,g⟩
    rcases Nat.lt_trichotomy m (point p w n) with l|l|l
    · exact False.elim (Bool.false_ne_true ((f.2 m l).symm.trans c))
    · exact l
    exact False.elim (Bool.false_ne_true ((g _ (safe p w n) l).symm.trans f.1))
  rintro rfl
  exact ⟨safe p w n,f.1,fun k _ l => f.2 _ l⟩

theorem answer (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) :
    (!localBit p w (Gauge.age p w n+Gauge.front p w n*8) (point p w n))=b := by
  let q := unitClock p w
  let r := Gauge.rank p w n
  let s := Gauge.age p w n+Gauge.front p w n*4
  let m := point p w n
  have g : localBit p w s m=true := ((first p w n m b v e).mpr rfl).2.1
  have a : -1-↑m=q.tap (Chase.rank r b) := by
    rw [show -1-↑m= -↑(m+1:Nat) by omega];exact pin p w n b v e
  have d : Gauge.age p w n+Gauge.front p w n*8+m/2=s+m/2+2^(r+2) := by
    unfold s r Gauge.front
    rw [Nat.pow_add _ _ 2];omega
  change (!localBit p w _ m)=b
  rw [localBit,Skate.compare,field,Gong.relative q rfl,a] at g ⊢
  rw [d]
  have u := q.front (s+m/2) (r+2)
  cases b
  · rw [u.2 _ (show q.tap (r+2)<q.tap (Chase.rank r false) from q.decrease (r+1)),g]
    rfl
  have z := Bool.eq_not_of_ne (bne_iff_ne.mp g)
  have k := Bool.eq_not_of_ne u.1
  change q.row (s+m/2+2^(r+2)) (q.tap (Chase.rank r true))=
    !q.row (s+m/2) (q.tap (Chase.rank r true)) at k
  rw [k,z,Bool.not_not]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
