import Rule30.QueueDialChaseScan

/-! At four widths the first discrepancy selects a ray. At eight
widths that very ray matches the original periodic west exactly for
a high head. The second date is independent of the encounter time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
open Gauge (rail)
open Cursor (seek)
open Gong (release)
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def ray (z i : Nat) : Int := -1-2*↑z-↑i

def echo (z i : Nat) (x : Row) := x (ray z i) == rail (ray z i)

def read (h z : Nat) (x : Row) (b : Bool) (next : Nat) :=
  ∃i,hit z (frame x (h*4)) (8*h) i ∧ i<8*h ∧
    b=echo z i (frame x (h*8)) ∧ next=z+i/2

theorem address (z : Nat) (p : Int) (a : p<0) (l : 2*z≤Skate.distance p) :
    ray z (Skate.distance p-2*z)=p ∧ z+(Skate.distance p-2*z)/2=Skate.distance p/2 := by
  unfold ray Skate.distance;unfold Skate.distance at l;omega

theorem measured {x : Row} {p : Int} {z h : Nat}
    (g : seek (-1) (frame x (h*4)) rail p) (l : 2*z≤Skate.distance p)
    (u : Skate.distance p<8*h) (c : Bool) (next : Nat) :
    read h z x c next ↔
      c=(frame x (h*8) p == rail p) ∧ next=Skate.distance p/2 := by
  have a := g.1
  obtain ⟨r,d⟩ := address z p (by omega) l
  simp only [read,reached g l,exists_eq_left,Nat.min_eq_right (by omega :
    Skate.distance p-2*z≤8*h),echo,r,d,show Skate.distance p-2*z<8*h by omega,true_and]

variable (p : CTS.Program) (w : Word)

def depth (j : Nat) := Skate.distance ((unitClock p w).tap j)

def rank (r : Nat) (b : Bool) := if b then r+2 else r+1

theorem increasing {i j : Nat} (l : i<j) (g : Bearing.level p w≤i) :
    depth p w i < depth p w j := by
  have a := Gauge.negative p w i g
  have b := (unitClock p w).decreasing l
  unfold depth Skate.distance;omega

theorem inside (j : Nat) (l : Bearing.level p w≤j+1) (g : w≠[]) (b : Bool) :
    depth p w (rank (j+1) b)<8*2^(j+1) := by
  have f := Skate.ready p w g
  have e : 12≤(2:Nat)^(j+3) :=
    Nat.le_trans (by decide : 12≤(2:Nat)^4) (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Skate.closer p w (j+3) e
  have d : 2^(j+3)=2^(j+1)*4 := by rw [show j+3=j+1+2 by omega,Nat.pow_add _ _ 2]
  rw [d] at a
  have y : (unitClock p w).tap (j+3)<(unitClock p w).tap (j+2) :=
    (unitClock p w).decrease (j+2)
  have u := Nat.two_pow_pos (j+1)
  cases b
  · change (-1-(unitClock p w).tap (j+2)).toNat<8*2^(j+1);omega
  change (-1-(unitClock p w).tap (j+3)).toNat<8*2^(j+1);omega

theorem four (j : Nat) (l : Bearing.level p w≤j+1) (b : Bool) (v : Word) :
    let q := unitClock p w
    let x := q.row (release (j+1) (b::v))
    seek (-1) (frame x (2^(j+1)*4)) rail (q.tap (rank (j+1) b)) := by
  intro q x
  unfold x
  rw [Gong.relative q rfl]
  exact (Gauge.witness p w j l b v (q.tap (rank (j+1) b)) 0).1.mpr (by cases b <;> rfl)

/-- The two alternatives differ by a factor two in the period of
the first discrepancy. The same four-width echo tests either. -/
theorem eight (j : Nat) (l : Bearing.level p w≤j+1) (b : Bool) (v : Word) :
    let q := unitClock p w
    let x := q.row (release (j+1) (b::v))
    let a := q.tap (rank (j+1) b)
    (frame x (2^(j+1)*8) a == rail a)=b := by
  intro q x a
  have f := (four p w j l b v).2.1
  change frame x (2^(j+1)*4) a≠rail a at f
  unfold x at f ⊢
  rw [Gong.relative q rfl] at f ⊢
  have d : 2^(j+1)*8=2^(j+1)*4+2^(j+3) := by
    rw [show j+3=j+1+2 by omega,Nat.pow_add _ _ 2];omega
  rw [d,←Nat.add_assoc]
  have u := q.front (release (j+1) (b::v)+2^(j+1)*4) (j+3)
  unfold a at f ⊢
  cases b
  · rw [u.2 _ (show q.tap (j+3)<q.tap (rank (j+1) false) from q.decrease (j+2))]
    exact beq_eq_false_iff_ne.mpr f
  have k := u.1
  simp only [rank,if_true] at f ⊢
  rw [Bool.eq_not_of_ne k,Bool.eq_not_of_ne f,Bool.not_not,beq_self_eq_true]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
