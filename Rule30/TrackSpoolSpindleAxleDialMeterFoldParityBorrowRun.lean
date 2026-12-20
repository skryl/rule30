import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrow

/-!
Every idle epoch reuses the same 32 sites. The apparatus executes
the parity mask on the normalized physical trit regardless of how many
full idle cycles were necessary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
open Ruler (frame)
open Packet (Has trit)
open Zero (Pending)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

def stock (j : Int) : Row := fun i=>
  if i<j-176 then decide (i%2=0) else 0x186addf.testBit (i-(j-176)).toNat
def mount (x : Row) (j : Int) (T : Nat) := board x (stock j) j T
def Okay (x : Row) (j : Int) (n : Nat) (v : Bool) :=
  At x j n v ∧ Has (frame x 102) (j-176) 32 0x186addf

variable {x : Row} {j : Int} {n k m T r : Nat} {v : Bool}

theorem installed (h : Pending x j (T+wait n v) true) (a : 12∣T) :
    Okay (frame (mount x j T) T) j n v := by
  obtain ⟨u,g⟩ := launched h a (stock j)
  refine ⟨u,?_⟩
  have z : Below (frame (frame (mount x j T) T) 102) (stock j) (j-144) := by
    apply Zero.restored (c:=clock)
    · intro i l
      rw [mount,g _ (by omega),target,if_pos l]
    exact fun i l=>u.drive (by unfold poll;omega)
  intro i l
  rw [z _ (by omega),stock,if_neg (by omega),show (j-176+↑i-(j-176)).toNat=i by omega]

theorem Okay.walk (h : Okay x j n v) (l : k<n)
    (s : Has (frame x (poll k)) (j-176) 32 (turn k)) (z : r≤96) :
    Has (frame x (poll k+r)) (j-176) 32 (roll (turn k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact s
  | succ r ih =>
    have u := h.1.drive (k:=poll k+r) (by unfold poll;omega)
    rw [clock,show (poll k+r)%96=(6+r)%96 by unfold poll;omega] at u
    have a := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-176+↑(32:Nat)=j-144 by omega];exact u)
    have q := Dial.advance (b:=32) a 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at q
    intro i r
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [r,decide_true,Bool.true_and]
    exact q i r

theorem Okay.rotor (h : Okay x j n v) (l : k≤n) :
    Has (frame x (poll k)) (j-176) 32 (turn k) := by
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have g := h.walk (k:=k) (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [returns,show poll k+96=poll (k+1) by unfold poll;omega] at g
    exact g

theorem Okay.lower (h : Okay x j n v) : Parity.Okay x j n v := by
  refine ⟨h.1,?_⟩
  have f : Has (frame x 102) (j-176) 32 (Plan.Packed.join 1 1 1 even) := h.2
  have z := (Has.split (n:=1) (m:=31) f).2
  rw [show j-176+↑(1:Nat)=j-175 by omega] at z
  exact z

theorem Okay.ready (h : Okay x j (64*n) v) (l : k≤n) :
    Has (frame x (readAt k)) (j-176) 48 (old (upper k) (parity k) (endMark k n) v false) := by
  have w := h.rotor (k:=64*k) (by omega)
  rw [period] at w
  simp only [old,Bool.toNat_false,Nat.mul_zero,Nat.xor_zero]
  refine w.append (m:=16) (b:=phase (endMark k n) v) ?_
  rw [show j-176+↑(32:Nat)=j-144 by omega,phase,endMark]
  split
  next a =>
    rw [decide_eq_true_eq] at a
    subst k
    exact h.1.output
  next a =>
    rw [decide_eq_true_eq] at a
    exact h.1.before (by omega)

theorem flipped {u p a : Bool} (f : Has x (j-176) 48 (old u p a v false)) :
    Has (flip x j) (j-176) 48 (old u p a v true) := by
  have q : ∀u p a v : Bool,∀i : Fin 48,
      (old u p a v true).testBit i.val=if i.val=40 then !(old u p a v false).testBit i.val
        else (old u p a v false).testBit i.val := by decide +kernel
  intro i l
  rw [q u p a v ⟨i,l⟩,flip]
  change (if i=40 then _ else _)=_
  simp only [f _ l]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow
