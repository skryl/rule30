import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchRun
import Rule30.Pulse

/-!
Simultaneous returns on the running latch. All dates and offsets are
in the original orbit. The width parameter n is an upper bound on the
number of initial eastern cells. The controller is independent of it.

An operation beginning at date k has its register on ray 3 - 144 k.
At date m its image on this ray is at 3 + 128 m - 144 k. Every
successive level waits for an integral number of periods of a longer
and longer eastern prefix. This preserves the earlier images and adds
a new one at the running head.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
set_option Elab.async false
set_option maxHeartbeats 900000

/-- A common launch bound suffices for a whole input family. -/
theorem blank {w n : Nat} (hw : w<2^n) : Pulse.Blank (row w) n := by
  intro i hi
  have a := Loop.lands (Loop.ring code) 0 w i.toNat
  rw [show (0:Int)+↑i.toNat=i by omega] at a
  exact a.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
    (Nat.pow_le_pow_right (by decide) (show n≤i.toNat by omega))))

def span (h k : Nat) := k+h
def depth (h k : Nat) := 144*(k+span h k)
def gap (n h k : Nat) := Pulse.delay n (depth h k)
def level (n h : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => level n h j+gap n h (level n h j)
def pos (m k : Nat) : Int := 3+128*↑m-144*↑k
def view (w m k u : Nat) (v : Int) := Rule30.run (row w) (128*m+u) (pos m k+v)

def Saved (w h m k : Nat) :=
  ∀u : Nat, ∀v : Int, ↑u-144*↑(span h k)≤v → view w m k u v=view w k k u v

variable {n h w m k j i : Nat}

theorem wide (n h k : Nat) : 144*(k+(k+h))<gap n h k := by
  have a := Nat.lt_two_pow_self (n:=n+depth h k)
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) a

theorem grow (n h : Nat) (ij : i<j) :
    level n h i+144*(level n h i+(level n h i+h))<level n h j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [level]
    by_cases e : i=j
    · subst i
      exact Nat.add_lt_add_left (wide n h (level n h j)) _
    have g := ih (by omega)
    omega

theorem order (n h : Nat) (ij : i≤j) : level n h i≤level n h j := by
  rcases Nat.eq_or_lt_of_le ij with rfl|a
  · exact Nat.le_refl _
  have g := grow n h a
  omega

theorem shift (hw : w<2^n) (hk : k≤m) (r u : Nat) (v : Int)
    (hv : ↑u-144*↑(span h k)≤v) :
    view w (m+r*gap n h m) k u v=view w m k u v := by
  let x := (3:Int)-144*↑k+v-↑u
  have hx : -(↑(depth h m):Int)≤x := by unfold x depth span at *; omega
  have eq (t : Nat) : view w t k u v=Pulse.cell (row w) (128*t+u) x := by
    unfold view Pulse.cell pos x
    congr 1
    omega
  have periods (a : Nat) : Pulse.cell (row w) (128*m+u+a*gap n h m) x=
      Pulse.cell (row w) (128*m+u) x := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul a (gap n h m),←Nat.add_assoc]
      exact (Pulse.periodic (blank hw) _ (depth h m) _ hx).trans ih
  rw [eq,eq,show 128*(m+r*gap n h m)+u=128*m+u+(128*r)*gap n h m by
    rw [Nat.mul_add,←Nat.mul_assoc];omega]
  exact periods _

theorem save (hw : w<2^n) (ij : i≤j) : Saved w h (level n h j) (level n h i) := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact fun _ _ _ => rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with e|e
    · rw [e]; exact fun _ _ _ => rfl
    intro u v hv
    have a := shift hw (order n h (show i≤j by omega)) 1 u v hv
    rw [Nat.one_mul] at a
    exact a.trans (ih (by omega) _ _ hv)

/-- This recurrence holds on a full arithmetic progression of dates. -/
theorem returnAt (hw : w<2^n) (ij : i≤j) (r : Nat) :
    Saved w h (level n h j+r*gap n h (level n h j)) (level n h i) := by
  intro u v hv
  exact (shift hw (order n h ij) r u v hv).trans (save hw ij _ _ hv)

/-- Entire input intervals for all the operations in the two windows
are disjoint. Even a radius-128*span cone for the last register is
contained in the stated bounds. -/
theorem separate (n h m : Nat) (ij : i<j) :
    pos m (level n h j)+128*↑(span h (level n h j))+2 <
      pos m (level n h i)-144*↑(span h (level n h i)) := by
  have b := grow n h ij
  have c : 0<level n h j := by omega
  unfold pos span
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Archive
