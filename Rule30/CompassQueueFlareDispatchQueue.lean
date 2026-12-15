import Rule30.CompassQueueFlareDispatchSound
import Rule30.CompassQueueFlareDispatchSource

/-! Load the five physical bits of (10,100) on a two-tick origin.
Every sender uses 22 ticks per strobe, with the initial launch
at tick zero. The deadline uses the sparse input and both possible
lengths, never the choice between them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Fast (Clock Top)
open Pulse (Word)

def stock : Row := fun i => if i<0 then bit (47+i) else (5:Nat).testBit i.toNat
theorem stockWest : Base stock 0 47 := by
  intro i h
  rw [stock,if_pos h,Int.sub_zero]

theorem stockEast : Top stock 0 5 := by
  intro i
  rw [stock,if_neg (by omega),Int.zero_add];rfl

def seed : Clock where
  x := stock
  d := 0
  P := 2
  E := 0
  B j := (0-inspect 0 (2^(j+1))).toNat
  H := stockEast.returns (k:=0) (by decide)
  L j := by
    have a := interior 0 (2^(j+1))
    rw [←Nat.pow_succ',show 0-↑(0-inspect 0 (2^(j+1))).toNat=inspect 0 (2^(j+1)) by omega]
    exact stockWest.changed (j+1)

theorem header : Binary.Loaded seed program := by unfold Binary.Loaded;decide

variable (u : Word) (b : Bool)

def baseAge := Binary.age 0 (tape u true)
def horizon := Binary.age (stepNo u) (result u)-baseAge u
def rank := stepNo u+(tail u).length+2
def row := board seed (stepNo u) (rank u) (baseAge u) (horizon u) (Binary.age 0 (tape u b))
def watch := reader seed (stepNo u) (rank u) (baseAge u) (horizon u)
  (Binary.age 0 (tape u b)) (d:=1) rfl
def tick (i : Nat) := 22*Binary.elapsed program (tape u b) i
def due := 22*horizon u
def siteAt := pin seed (horizon u)

theorem raw : Binary.Loaded (watch u b) program := loaded _ _ _ _ _ _ _ header

theorem bands (n : Nat) :
    Binary.table (watch u b) 5 (Ruler.frame (row u b) (22*n))=
      [true,false,true,false,false] := Binary.read _ (raw u b) n

theorem literal : (watch u b).x=row u b ∧ (watch u b).P=22 ∧
    (watch u b).E=Binary.age 0 (tape u b) := ⟨rfl,rfl,rfl⟩

theorem readerAt (i : Nat) :
    (watch u b).row (Binary.elapsed program (tape u b) i)=
      Ruler.frame (row u b) (tick u b i) := rfl

theorem phaseZero (i : Nat) : 11∣tick u b i :=
  onBeat seed (stepNo u) (rank u) (baseAge u) (horizon u)
    (Binary.age 0 (tape u b)) (d:=1) rfl _

theorem gap : Binary.age 0 (tape u false)=baseAge u+2^stepNo u := by
  rw [baseAge,extension,Binary.age,Binary.age,Binary.appended,(lengths u).1,stepNo,
    Nat.pow_succ 2 (writer u),show Binary.body [false]=1 by decide]
  omega

theorem actualTime : tick u true (stepNo u)=due u := by
  have g : (stateAt u true (stepNo u)).tape=result u := by rw [emitted];rfl
  unfold stateAt at g
  rw [tick,Binary.elapsed,g]
  rfl

theorem time : contact seed (horizon u)=due u := by
  rw [contact,show seed.P=2 from rfl,due]
  omega

theorem depth : rank u+1=stepNo u+(result u).length ∧
    rank u+1=stepNo u+2*weight u+4 := by
  rw [rank,result,List.length_append,tail,List.length_cons,sizePair,show alarm.length=3 by decide]
  omega

theorem enough : stepNo u≤rank u+1 := by unfold rank;omega

theorem landing :
    (watch u b).tap (rank u+1)+↑(due u)=siteAt u :=
  address seed (stepNo u) (rank u) (baseAge u) (horizon u)
    (Binary.age 0 (tape u b)) (d:=1) rfl

theorem location : siteAt u=159+104*↑(due u) := by
  rw [siteAt,pin,time]
  unfold Key.tap Focus.station Key.address gate
  omega

theorem both : run (row u b) (due u) (siteAt u)=b := by
  rw [row,←time,siteAt]
  cases b
  · rw [gap]
    exact cold seed _ _ _ _ (enough u)
  exact hot seed _ _ _ _ (enough u)

theorem available (i : Nat) (l : b=true → i<stepNo u) :
    Focus.Path.live program (tape u b) (i+1) := by
  cases b
  · exact unbounded u _
  intro j h
  exact reached u _ (Nat.lt_of_lt_of_le h (l rfl))

theorem command (i : Nat) (l : b=true → i<stepNo u) :
    let x := Ruler.frame (row u b) (tick u b i)
    let c := watch u b
    let s := stateAt u b i
    Binary.parse c 5 x i s.tape=true ∧
    ∃ r,0<r ∧ (∀ d,Binary.Move c [2,3] x d ↔ d=r) ∧
      tick u b i+22*r=tick u b (i+1) ∧ Binary.State c (CTS.next s)
        (Binary.elapsed program (tape u b) (i+1)) := by
  obtain ⟨_,a,r,w,m,g,z⟩ := Binary.move (raw u b) (literal u b).2.2 (available u b i l)
  refine ⟨a,r,w,m,?_,?_⟩
  · rw [tick,tick,←g,Nat.mul_add]
  rw [←g]
  exact z

theorem emits : Binary.parse (watch u true) 5 (Ruler.frame (row u true) (due u))
    (stepNo u) (result u)=true := by
  have g : (stateAt u true (stepNo u)).tape=result u := by rw [emitted];rfl
  rw [←actualTime,←readerAt,←g]
  obtain ⟨_,a,l⟩ := Binary.reaches (literal u true).2.2 (reached u)
  exact (Binary.parsed _ a l ..).mpr ⟨rfl,rfl⟩

theorem confirmation : (∃ i,Binary.Report (watch u b) [2,3] 1 i 0) ↔ b=true :=
  (Binary.observer _ (p:=target) (raw u b) (literal u b).2.2).symm.trans (decision u b)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
