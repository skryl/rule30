import Rule30.TwoFiveZeroPort

/-!
A single physical zero wire fans out to the signed increment and
the permanent detector. The two versions differ at just that one
site in the row at command time. Earlier commands are preserved.
-/
namespace Rule30.Two.Feedback.Five.ZeroPort
open Rotor.Front.Pair.Compass (stock)
open Rotor.Front.Pair.Compass.DoubleTape.Direction (second)
open Ruler (frame)
open ZeroCone (test tap)

def size (m : Nat) (d : Device) :=
  let a := Receiver.rounds (tap m)
  Handoff.span a d+Handoff.delay a d

def pairAt (x : Row) (j : Int) := (x (j+1)).toNat+2*(x j).toNat
def pairSite (m : Nat) (d : Device) (t : Nat) : Int := 184+↑t+distance m d
def date (m : Nat) := Receiver.date (tap m) Device.skip

variable {m n i : Nat}

theorem left (d : Device) (le : m≤n) (j : Int) (hj : j< -66*↑(size m d)) :
    board m n d j=Wall.stripe j := by
  have e := Handoff.exterior (Receiver.live (good d le).ready)
  have a := e (j-6*↑(size m d)) (by change _ < -(72:Int)*↑(size m d);omega)
  have b : Wall.stripe (j-6*↑(size m d))=Wall.stripe j := by
    unfold Wall.stripe
    rw [show (j-6*↑(size m d))%2=j%2 by omega]
  exact a.trans b

theorem right (m n : Nat) (d : Device) (j : Int) (hj : mark m n d<j) :
    board m n d j=stock 58 (j-distance m d) := by
  rw [background,Rotor.Front.Pair.Compass.DoubleTape.clear,if_neg (by omega)]
  apply stock_cell
  unfold mark at hj
  rw [shape] at hj
  omega

theorem installed (m n : Nat) (d : Device) :
    board m n d (mark m n d)=false := (real_mark m n d).2

theorem action_at (m n : Nat) (d : Device) (t : Nat) :
    pairAt (run (board m n d) t) (pairSite m d t)=second (frame (core m n d) t) := by
  unfold pairAt pairSite distance board
  rw [show 184+↑t+FromRay.distance 184 (tap m) d+1=185+↑t+FromRay.distance 184 (tap m) d by omega,
    FromRay.physical,FromRay.physical]
  rfl

theorem test_at (m n : Nat) (d : Device) (hi : i≤n) :
    run (board m n d) (test i) (200+↑(test i)+distance m d)=decide (i=n) := by
  rw [board,distance,FromRay.physical]
  exact (ZeroCone.read (live m n d) hi).1

/-- All countdown commands run on the same board, even after a
    selected five-state computation has produced its alarm. -/
theorem command (m n : Nat) (d : Device) (hi : i≤n) :
    let y := board m n d
    let old := 129280*i+24
    let new := 129280*i+5922
    let hit := run y (test i) (200+↑(test i)+distance m d)
    pairAt (run y old) (pairSite m d old)=1 ∧ hit=decide (i=n) ∧
      pairAt (run y new) (pairSite m d new)=1+hit.toNat := by
  obtain ⟨a,b,c⟩ := ((live m n d : ZeroCone.Live _ _).remaining hi).command
  rw [a] at c
  rw [←Ruler.add] at a
  rw [←Ruler.add,←Ruler.add] at c
  dsimp only
  rw [action_at,action_at,test_at m n d hi]
  refine ⟨a,rfl,?_⟩
  rw [c,←show test i=129280*i+5911 by unfold test Rotor.Front.Pair.Compass.DoubleTape.Direction.strike;omega,
    (ZeroCone.read (live m n d) hi).1]
  cases decide (i=n) <;> rfl

theorem edited_arithmetic (d : Device) (le : m≤n) :
    pairAt (run (intervention m n d) 11) (pairSite m d (test m+11))=if m=n then 1 else 2 := by
  let z := FromRay.physicalEdit (core m n d) 184 (tap m) d (test m) 200
  change pairAt (run z 11) _=_
  unfold z pairAt pairSite distance
  rw [show 184+↑(test m+11)+FromRay.distance 184 (tap m) d+1=
      185+↑(test m+11)+FromRay.distance 184 (tap m) d by omega,
    FromRay.physical_after,FromRay.physical_after]
  simpa only [decide_eq_true_eq] using (ZeroCone.read (live m n d) le).2.2.2

theorem shared (le : m≤n) :
    let d := Device.skip
    let y := board m n d
    let u := test m
    let j := zeroWire m d
    let z := intervention m n d
    let w := pairSite m d (u+11)
    run y u j=decide (m=n) ∧
    (∀ k, z k≠run y u k ↔ k=j) ∧
    pairAt (run y (u+11)) w=(if m=n then 2 else 1) ∧
    pairAt (run z 11) w=(if m=n then 1 else 2) ∧
    (∀ t, detector.fires (run y t) ↔ t=date m ∧ m=n) ∧
    (∀ t, detector.fires (run z t) ↔ u+t=date m ∧ m<n) := by
  refine ⟨test_at _ _ _ le,fun _ => Recurrent.toggle_one ..,?_,edited_arithmetic _ le,
    alarm le,alternative le⟩
  have e := command m n Device.skip le
  dsimp only at e
  rw [test_at _ _ _ le] at e
  rw [show test m+11=129280*m+5922 by
    unfold test Rotor.Front.Pair.Compass.DoubleTape.Direction.strike;omega,e.2.2]
  by_cases q : m=n <;> simp [q]

/-- A single fixed template, with no restriction on the input. -/
theorem zero (n t : Nat) :
    detector.fires (run (board 0 n Device.skip) t) ↔ t=date 0 ∧ n=0 := by
  rw [alarm (Nat.zero_le n),eq_comm (a:=0) (b:=n)]
  rfl

end Rule30.Two.Feedback.Five.ZeroPort
