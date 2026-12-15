import Rule30.CompassQueueFlareBeaconBoard

/-! One common physical program for the input pair. There are
two single-one appendants, k zeros and an empty marked rule.
The clock reads the raw appendant bits from its own row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open Fast (Clock Top shape raw)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)

def input (b : Bool) := [true,b]
def program (k : Nat) : CTS.Program where
  size := 4
  positive := by decide
  rules i := if i.val<2 then [true] else if i.val=2 then zeros k else []

def target (k : Nat) : Plan.Target where
  prog := program k
  mark := ⟨3,by change 3<4;decide⟩
  width := k+2
  expands := by omega
  fits := by
    intro i
    change (if i.val<2 then [true] else if i.val=2 then zeros k else []).length≤k+2
    split
    · simp
    split <;> simp [zeros]

variable (k : Nat) (b : Bool)

theorem behind : border k≤pos k := by unfold border pos;omega

theorem shapeEq : shape (program k)=[1,1,k,0] := by
  change [1,1,(zeros k).length,0]=_
  simp [zeros]

theorem rawEq : raw (program k)=true::true::zeros k := by
  change true::true::(zeros k++[])=_
  rw [List.append_nil]


section
variable {x : Row} {a r : Int} (u : Top x a (high b)) (v : Base x r 47) (d : r≤a)

def mount : Clock where
  x := x
  d := a+22
  P := 2
  E := launch 0 (input b)
  H := by
    intro i l
    exact u.returns (P:=2) (k:=22) (by cases b <;> decide) i (by omega)
  B j := (a+22-inspect r (2^(1+j))).toNat
  L j := by
    have h := interior r (2^(1+j))
    have right := d
    rw [show 2*2^j=2^(1+j) from (Nat.pow_add 2 1 j).symm,
      show a+22-↑(a+22-inspect r (2^(1+j))).toNat=
        inspect r (2^(1+j)) by omega]
    exact v.changed _

theorem mountLoaded : (mount b u v d).Loaded (program k) := by
  rw [Clock.Loaded,rawEq]
  apply List.ext_getElem
  · rw [Clock.table,List.length_ofFn]
  intro i h l
  simp only [Clock.table,List.getElem_ofFn]
  change frame (x) 1 (a+22+1+↑i)=_
  have z := ((u.run 1).higher 23) i
  rw [show Ray.walk (high b) 1>>>23=3 by cases b <;> decide,
    show a+↑(23:Nat)=a+22+1 by omega] at z
  rw [z]
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3<2^2 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [zeros]

theorem mountZero : (mount b u v d).row 0=x := by
  funext i
  simp [Clock.row,mount,frame,run]

theorem mountOriginal : (mount b u v d).tap 4=a+11 := by
  have h : Top ((mount b u v d).row 0) (a+11) (high b>>>11) := by
    rw [mountZero]
    exact u.higher 11
  exact Rejoin.locate h (firstBit b)

theorem mountGenerated : (mount b u v d).tap 10=a := by
  have h : Top ((mount b u v d).row 0) (a) (high b) := by rw [mountZero];exact u
  apply Rejoin.locate h
  exact (congrArg (Ray.walk (high b)) (show (mount b u v d).P*2^10=2048 by rw [show (mount b u v d).P=2 from rfl])).trans (lastBit b)


end

def clock := mount b (top k b) (wall k b) (behind k)

theorem loaded : (clock k b).Loaded (program k) :=
  mountLoaded k b (top k b) (wall k b) (behind k)

theorem zero : (clock k b).row 0=board k b :=
  mountZero b (top k b) (wall k b) (behind k)

theorem original : (clock k b).tap 4=pos k+11 :=
  mountOriginal b (top k b) (wall k b) (behind k)

theorem generated : (clock k b).tap 10=pos k :=
  mountGenerated b (top k b) (wall k b) (behind k)

theorem reads : (clock k b).row 0 ((clock k b).tap 4)=b := by
  rw [zero,original,inputCell]

theorem middle : (clock k b).tap 10+↑(ticks k)=6 := by rw [generated,pos];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
