import Rule30.CompassBellSyncSetup

/-!
Translate the delayed survivor by running the timer against record
intervals on this same row stream. The finite cycle subtracts the
old translation and the exact gain of the appended bit. Four more
records supply the next translation. The timer's first zero then
selects the updated row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Sync
open Plan (Target)
open Pulse (Word)
open HeadPilot (q live)
open Duet (Slot slot cap)

variable {p : Target} {z j k n : Nat} {w : Word}

def period (z : Nat) := 8192*cap z
def active (e : Slot p) (z : Nat) (l b : Bool) := 4096*cap z+e.speed z l b

theorem positivePeriod (z : Nat) : 0<period z :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem portion (e : Slot p) (z : Nat) (l b : Bool) :
    0<active e z l b ∧ active e z l b<period z := by
  have h := Duet.ratio e z l b
  rw [Duet.width] at h
  unfold active period
  omega

theorem cycles (a : 0<k) (z : Nat) :
    Heads.edge z k*128=unit (k-1)*period z := by
  rw [Heads.edge,Duet.scale k a,period]
  rw [Nat.mul_right_comm (unit (k-1)) 64 (cap z),Nat.mul_comm 8192,
    Nat.mul_assoc (unit (k-1)*cap z),Nat.mul_assoc]

theorem debit (a : 0<k) (p : Target) (z : Nat) (l b : Bool) :
    unit (k-1)*active (slot p k) z l b=base z k+gain p z k l [b] := by
  rw [Duet.speed p z k a,active,Nat.mul_add,base,Heads.edge,Duet.scale k a]
  rw [Nat.mul_right_comm (unit (k-1)) 64 (cap z),Nat.mul_comm 4096,
    Nat.mul_assoc (unit (k-1)*cap z),Nat.mul_assoc]

def Coast (e : Slot p) (z : Nat) (l b : Bool) (x : Row) (i : Pointer) (y : Row) :=
  ∃ t, roll x 1 t ∧ ∃ r, Brake (period z) (active e z l b) x i t r ∧
    ∃ u, roll (q.after x t) 4 u ∧ Land (q.after x (t+u)) r y

theorem coast (p : Target) (z k : Nat) (a : 0<k) (l b : Bool) (s : Nat) (y : Row) :
    Coast (slot p k) z l b (live (Heads.edge z k*128)) (place (↑(base z k)-s)) y ↔
      y=live (base z (k+1)+(s+gain p z k l [b])) := by
  let H := Heads.edge z k
  have t1 (t) : roll (live (H*128)) 1 t ↔ t=H*128 :=
    (milestone z k t (by decide : 0<128) milestones.2.2.2.1).trans (by omega)
  have b1 (r) : Brake (period z) (active (slot p k) z l b) (live (H*128))
      (place (↑(base z k)-s)) (H*128) r ↔ r=place (-(↑(s+gain p z k l [b]):Int)) := by
    rw [show H*128=_ from cycles a z,Brake.exact (positivePeriod z),debit a]
    rw [show (↑(base z k):Int)-s-↑(base z k+gain p z k l [b])=
      -(↑(s+gain p z k l [b]):Int) by omega]
  have t2 (u) : roll (q.after (live (H*128)) (H*128)) 4 u ↔ u=H*3840 := by
    rw [Ring.advance,show H*128+H*128=H*256 by omega]
    exact (milestone z k u (by decide : 0<256) milestones.2.2.2.2).trans (by omega)
  change Coast _ _ _ _ (live (H*128)) _ _ ↔ _
  simp only [Coast,t1,b1,t2,exists_eq_left]
  rw [Ring.advance,landed,baseNext,show base z k=H*64 from rfl,
    show H*128+(H*128+H*3840)=H*64*64 by omega]

def Transfer (a e : Slot p) (z : Nat) (l b : Bool) (x y : Row) :=
  ∃ t, Pass z (tint z e.odd) 6 a x t e ∧
    Coast e z l b (q.after x t) (sweep false x (place 0) t) y

theorem march (p : Target) (z j : Nat) (w : Word) (t : Nat) :
    let k := j+w.length
    Pass z (tint z (odd k)) 6 (slot p j) (rowAt p z j w) t (slot p k) ↔
      t=base z k-age p z j w := by
  let k := j+w.length
  have f := pass p z j w (r:=base z k) (.inr rfl)
    (c:=65) (by unfold base k;omega) (by decide) milestones.2.2.1 t (slot p k)
  rw [residueBase] at f
  have h := ageEnd p z j w
  apply f.trans
  unfold base k
  simp only [and_true,eq_self]
  omega

theorem transfer (p : Target) (z j : Nat) (a : 0<j) (w : Word) (b : Bool) (y : Row) :
    Transfer (slot p j) (slot p (j+w.length)) z w.isEmpty b (rowAt p z j w) y ↔
      y=rowAt p z j (w++[b]) := by
  let k := j+w.length
  have g : age p z j w≤base z k := by have := ageEnd p z j w;unfold base k;omega
  let t := base z k-age p z j w
  have e : q.after (rowAt p z j w) t=live (Heads.edge z k*128) := by
    rw [rowAt,Ring.advance]
    apply congrArg live
    unfold t k base at *
    omega
  have h : sweep false (rowAt p z j w) (place 0) t=place (↑(base z k)-age p z j w) := by
    rw [rowAt,swept,if_neg (by decide),Int.zero_add]
    congr 1
    unfold t
    omega
  have u (v : Nat) :
      Pass z (tint z (slot p k).odd) 6 (slot p j) (rowAt p z j w) v (slot p k) ↔ v=t :=
    march p z j w v
  change Transfer _ (slot p k) _ _ _ _ _ ↔ _
  simp only [Transfer,u,exists_eq_left]
  rw [e,h,coast _ _ _ (by unfold k;omega),show k=j+w.length from rfl,
    ageWrite,rowAt,endAdd]

end Rule30.Rotor.Front.Pair.Compass.Bell.Sync
