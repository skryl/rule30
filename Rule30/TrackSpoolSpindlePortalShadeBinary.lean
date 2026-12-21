import Rule30.TrackSpoolSpindlePortalShadeFront
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRead

/-!
Derive all physical quotient clocks from U. Rank k is the first
ray that changed after 2^k pulses on blank stock. On every such
group, all preceding rays return, and the rank itself complements.
The trace crossing this cut is computed without any later data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Binary
open Front
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Crystal
variable {x : Tape} {n d j t i k m : Nat} {u v : Trace}

def source : Dial.Source := ⟨carrier,carrier.take 14,rfl⟩
def rank (k : Nat) := Dial.pin source k
def ticks (k : Nat) := 15*2^k
def group (k : Nat) := many clock (2^k)
def lift : Nat → Trace → Trace
  | 0,u => u
  | d+1,u => issueBit (lift d u) false
def wall (k : Nat) := lift (rank k) (group k)

theorem bounds (k : Nat) : k≤rank k ∧ rank k<2*ticks k := by
  constructor
  · induction k with
    | zero => omega
    | succ k ih =>
      have f : rank k<rank (k+1) := Dial.inc _ _
      omega
  have f : rank k≤2*ticks k-1 := Dial.bound _ _
  have u : 0<ticks k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  omega

theorem single (u : Trace) (b : Bool) : (issueBit u b).length=u.length := by
  induction u generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [issueBit,List.length_cons,ih,List.length_cons]

theorem sizeLift (d : Nat) (u : Trace) : (lift d u).length=u.length := by
  induction d with
  | zero => rfl
  | succ d ih => rw [lift,single,ih]

theorem sizeGroup (k : Nat) : (group k).length=ticks k := by
  rw [group,many,List.length_reverse,train_len]
  rfl

theorem sizeWall (k : Nat) : (wall k).length=ticks k :=
  (sizeLift _ _).trans (sizeGroup k)

theorem rising (h : Future x n u) (w : Blank x n d) : Future x (n+d) (lift d u) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have p := pushOne (ih (fun j g=>w j (by omega)))
    rw [w d (by omega)] at p
    exact p

theorem resetting (h : Future x n (group k)) (w : Blank x n (rank k)) :
    Blank (steps x (ticks k)) n (rank k) ∧
    steps x (ticks k) (n+rank k)=(!x (n+rank k)) := by
  have p : Dial.Feeds source x n (2^k) := by
    rw [Future,sizeGroup,group,many,List.reverse_reverse] at h
    exact h
  have g : drop (steps x (ticks k)) n=Dial.applyAt source (2^k) (drop x n) :=
    Dial.arrive p (Nat.le_refl _) rfl
  have l : ∀j<Dial.pin source k,drop x n j=Field.empty j := w
  have e := Field.Machine.Fixed.delta (Dial.route source (2^k)) l
  have b := fillLocalMany l (Dial.route source (2^k))
  rw [←show Dial.cell source (2^k)=fillTrace (Dial.route source (2^k)) Field.empty from rfl,
      Dial.high] at e
  constructor
  · intro j z
    exact (congrFun g j).trans ((b _ z).trans (Dial.low source k j z))
  change drop (steps x _) n _=(!drop x n _)
  rw [g]
  exact (by decide : ∀a b : Bool,(a ^^ true)=(b ^^ false) → a= !b) _ _ e

theorem once (h : Future x n (group k++u)) (w : Blank x n (rank k)) :
    Future x (n+rank k) (wall k) ∧
    Future (steps x (ticks k)) n u ∧ Blank (steps x (ticks k)) n (rank k) ∧
    steps x (ticks k) (n+rank k)=(!x (n+rank k)) := by
  obtain ⟨p,q⟩ := taken h (sizeGroup k)
  exact ⟨rising p w,q,resetting p w⟩

end Binary
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
