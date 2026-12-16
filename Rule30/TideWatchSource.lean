import Rule30.FlareRepeatSource
import Rule30.WatchHeadCanalNeedleReject
import Rule30.TideCursorLane

/-! One stationary oscillator and an independent on-row program.
The program repeatedly replaces a high with another high. The
ordinary inputs differ only at site 34. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}

def seed (b : Bool) : Nat := if b then 0x8e05ec4c else 0x9e05ec4c
def row (b : Bool) := input (fun i => (seed b).testBit (i.toNat+2))

theorem known (b : Bool) : Pool (row b) := pool _

theorem lane (b : Bool) : TapeLane (row b) (seed b) := by
  intro i
  by_cases l : i<2
  · have e : ∀j : Fin 2,row b (6+↑j.val)=(seed b).testBit j.val := by
      cases b <;> decide +kernel
    exact e ⟨i,l⟩
  rw [row,input,if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem top (b : Bool) : Top (row b) 6 (seed b) := lane b

theorem pins (i : Int) : row false i≠row true i ↔ i=34 := by
  by_cases g : i<6
  · rw [row,row,input,input]
    split
    · simp;omega
    rw [if_pos (by omega),if_pos (by omega)];simp;omega
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=6+↑j := ⟨(i-6).toNat,by omega⟩
  rw [lane false,lane true]
  have v : seed false ^^^ seed true=2^28 := by decide
  have h := congrArg (fun z : Nat => z.testBit j) v
  dsimp only at h
  rw [Nat.testBit_xor,Nat.testBit_two_pow] at h
  rw [show ∀c e : Bool,c≠e ↔ (c ^^ e)=true by decide,h,decide_eq_true_eq]
  omega

theorem blank (b : Bool) (i : Int) (l : 37<i) : row b i=false := by
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=6+↑j := ⟨(i-6).toNat,by omega⟩
  rw [lane]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show seed b<2^32 by cases b <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem western (b : Bool) : Base (row b) (-88) 47 := by
  intro i g
  rw [(known b).1 _ (by omega)]
  congr 1
  omega

def clock (b : Bool) : Clock where
  x := row b
  d := 37
  P := 1
  E := age 0 [b]
  H := by
    intro i l
    exact (top b).returns (P:=1) (k:=31) (by cases b <;> decide) i (by omega)
  B j := (37-inspect (-88) (2^j)).toNat
  L j := by
    have g := interior (-88) (2^j)
    rw [Nat.one_mul,show 37-↑(37-inspect (-88) (2^j)).toNat=inspect (-88) (2^j) by omega]
    exact (western b).changed _

theorem loaded (b : Bool) : Binary.Loaded (clock b) Repeat.loop := by
  change (List.ofFn fun i : Fin (Fast.raw Repeat.loop).length =>
    row b (37+↑i.val))=Fast.raw Repeat.loop
  cases b <;> decide +kernel

theorem position (b : Bool) (t : Nat) (i : Int) :
    (clock b).row t i=run (row b) t (i+↑t) := by
  change frame (row b) (1*t) i=_
  rw [Nat.one_mul];rfl

theorem commands (b : Bool) (k : Nat) (e : live Repeat.loop [b] (k+1)) :
    let u := Repeat.date b k
    let c := clock b
    let s := Repeat.tape b k
    Binary.State c s u ∧ Binary.parse c 1 (c.row u) k s.tape=true ∧
      ∃ t,0<t ∧ (∀ j,Binary.Move c (Fast.shape Repeat.loop) (c.row u) j ↔ j=t) ∧
        u+t=Repeat.date b (k+1) ∧ Binary.State c (CTS.next s) (u+t) :=
  Binary.move (loaded b) rfl e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
