import Rule30.Quad.GliderDelayInput
import Rule30.Quad.GliderRewind
import Rule30.WatchHeadReturn

/-!
The waiting records supply the same pair of temporal columns as a
periodic right half-line. For this reference orbit the first 1 is
at site 1. At arrival of the real marker the 1 at site 0 launches
a new scan into exactly the same lower memory.
-/
namespace Rule30.Quad.Glider.Delay
open Packet Ruler
open HeadContact (Train)
open Courier (Below)

private def ambient := frame (Hidden.bank Hidden.blank) 13

private theorem ambientClock : Clock ambient 0 13 := by
  intro t
  let r := (13+t)%46
  have h : r<46 := Nat.mod_lt _ (by decide)
  have a := Hidden.block Hidden.blank 0
  rw [Int.mul_zero] at a
  have u := after a r (m:=2) (by omega)
  rw [ambient,←add,show 13+t=46*((13+t)/46)+r by unfold r;omega,
    add,Hidden.repeats,←show 13+t=46*((13+t)/46)+r by unfold r;omega]
  apply u.replace (Nat.le_refl _)
  simp [agree,rail,r,Hidden.blank,show Plan.Packed.ones 2=3 by decide,Nat.and_assoc]

def ground : Row := fun i => if i<0 then false else ambient i

private theorem groundSame (i : Int) (hi : i≥0) : ground i=ambient i := by
  rw [ground,if_neg (by omega)]

theorem groundClock : Clock ground 0 13 := by
  intro s i hi
  rw [same groundSame s _ (by omega)]
  exact ambientClock s i hi

theorem groundStart : ground 0=false ∧ ground 1=true := by
  have h := groundClock 0
  rw [origin] at h
  exact ⟨(h 0 (by decide)).symm.trans (by decide +kernel),
    (h 1 (by decide)).symm.trans (by decide +kernel)⟩

theorem groundPeriod (n : Nat) (i : Int) (hi : i≥0) :
    frame ground (46*n) i=ground i := by
  rw [same groundSame _ _ hi,groundSame _ hi,ambient,←add,Nat.add_comm 13,add,Hidden.repeats]

def receiver : Train where
  seed := ground
  site := 1
  period := 46
  active := by decide
  start := by
    refine ⟨groundStart.2,?_⟩
    intro i hi
    by_cases h : i<0
    · rw [ground,if_pos h]
    rw [show i=0 by omega,groundStart.1]
  ready := fun i hi => groundPeriod 1 i (by omega)

/-- Number of rays below the actual launch site, which is one ray
nearer the waiting data than the reference launch. -/
def address (i : Nat) := receiver.distance i-1

theorem positive (i : Nat) : 0<address i := by
  have h : receiver.phase (2^i) 0=false :=
    (groundPeriod (2^i) 0 (by decide)).trans groundStart.1
  have y := receiver.value i 1
  rw [Nat.mul_one,HeadContact.Train.ray,show receiver.site=1 by rfl] at y
  have lo := (receiver.bounds i).1
  by_cases e : 0<address i
  · exact e
  unfold address at e
  rw [show (1:Int)-↑(receiver.distance i)=0 by omega,h] at y
  contradiction

theorem bounds (i : Nat) : i≤address i ∧ address i<92*2^i := by
  obtain ⟨lo,hi⟩ := receiver.bounds i
  change receiver.distance i<2*(46*2^i) at hi
  unfold address
  omega

theorem increasing {i k : Nat} (h : i<k) : address i<address k := by
  have a := receiver.increasing h
  have b := (receiver.bounds i).1
  unfold address
  omega

theorem ray (i : Nat) : receiver.ray i=-(address i:Int) := by
  rw [HeadContact.Train.ray,show receiver.site=1 by rfl]
  have a := (receiver.bounds i).1
  unfold address
  omega

variable {x : Row} {w : List Bool}

theorem reference (u : Row) (upper : ∀ j≥0,u j=ground j) (w : List Bool) :
    Below (arrive w u) (frame u (elapsed w)) 0 := by
  have wait := (loaded w u).wave.1
  have h (t : Nat) (ht : t≤elapsed w) :
      Below (frame (start w u) t) (frame u t) 0 := by
    induction t with
    | zero =>
      rw [origin,origin]
      intro i hi
      rw [start,if_pos hi]
    | succ t ih =>
      have a : Has (frame u t) 0 2 (rail (13+t)) := by
        intro i hi
        rw [same upper _ _ (by omega)]
        exact groundClock _ _ hi
      have b := wait t (by omega)
      have c (i : Nat) (hi : i<2) :
          frame (start w u) t (0+↑i)=frame u t (0+↑i) := (b i hi).symm.trans (a i hi)
      rw [add,add]
      exact ((ih (by omega)).next (c 0 (by decide)) |>.next (c 1 (by decide))).tick
  exact h _ (Nat.le_refl _)

end Rule30.Quad.Glider.Delay
