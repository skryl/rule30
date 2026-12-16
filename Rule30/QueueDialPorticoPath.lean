import Rule30.QueueDialPorticoAge

/-! The same band and program determine each positive wait. Every live wait exceeds K strobes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


def moves (q : Clock) (size len m r : Nat) (x : Row) (t : Nat) :=
  ∃j b v,q.parse x j (b::v)=true ∧
    let d := q.wait size len x j b v
    scaled m r j (b::v)+t=times m r (j+3)*(launch j (b::v)+d)

variable (p : CTS.Program) (w : Word) (n : Nat)
theorem costs (b : Bool) (v : Word) (g : flow p w n=b::v) :
    age p w n+cost p (3*n) b v=age p w (n+1) := by
  rw [age,age,Bearing.openAt,Bearing.openAt,Nat.mul_succ,ForwardLoom.Spur.Walker.symbols p w n b v g,
    g,(crossed ..).2]

theorem margin (b : Bool) (v : Word) (g : flow p w n=b::v) :
    start p w n+K p w n≤start p w (n+1) := by
  have d : times w.length (width p) (3*n)≤times w.length (width p) (3*(n+1)) := by
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    have u := Nat.mul_le_mul_left (width p) (show 3*n≤3*(n+1) by omega)
    unfold order;omega
  have l : 2^(3*n)≤cost p (3*n) b v := by
    rw [cost]
    apply Nat.le_trans _ (Nat.le_add_right ..)
    unfold skip;split
    · exact Nat.le_refl _
    exact Nat.le_add_right ..
  change times _ _ _*age p w n+K p w n≤times _ _ _*age p w (n+1)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ d)
  rw [←costs p w n b v g,Nat.mul_add,K,Nat.pow_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul (by unfold times level;omega) l) _

theorem motion (b : Bool) (v : Word) (g : flow p w n=b::v) (t : Nat) :
    moves (meter p w) p.size (data p).length w.length (width p) (opening p w n) t ↔
      start p w n+t=start p w (n+1) := by
  have h := (meter p w).duration (Bearing.loaded p w) (start p w n) (3*n) b v
  change (meter p w).wait _ _ (opening p w n) _ _ _=_ at h
  have z : start p w (n+1)=times w.length (width p) (3*n+3)*(launch (3*n) (b::v)+cost p (3*n) b v) := by
    change times _ _ _*age p w (n+1)=_
    rw [←costs p w n b v g,Nat.mul_succ,age,Bearing.openAt,g]
  rw [z,start,g,←h]
  constructor
  · rintro ⟨j,c,u,r,y⟩
    obtain ⟨rfl,e⟩ := (parse p w n ..).mp r
    rw [g] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact y
  intro y
  exact ⟨3*n,b,v,(parse p w n ..).mpr ⟨rfl,g.symm⟩,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
