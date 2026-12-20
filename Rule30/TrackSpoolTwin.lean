import Rule30.TrackSpoolStack

/-! Duplicating each freely chosen bit gives a fourth exact pass.
Two adjacent singleton visits cause one switch each. Their output
is one X0 at phase 4, so the second lane reads a permanent X0 mark
and cursor there. The address change depends only on lane parity. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window Window.Frame
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 100000

def twins (bs : Word) := bs.flatMap fun b => [b,b]
def second (x : Row) (j : Int) :=
  let (a,b,c,d,_,_) := xSites x j
  let s := xHead (fill x j) 1 (a,b,c,d,x (j+300),x (j+305))
  append s (pair1 (spare x j) (extraX x j) ++ pair2 (spare x j) (extraX x j))
def both (x : Row) (z : Int) : Config :=
  let a := sample x z 2 false
  let b := second (run x 750) (z+pitch+500)
  ⟨b.phase,a.tape++b.tape⟩
def paired (x : Row) (z : Int) : Nat → Config
  | 0 => source []
  | n+1 => append (both x z) (paired x (z+pitch+pitch) n).tape

theorem localSecond {x y : Row} {j : Int} (h : agree x y j 900) :
    second x j=second y j := by
  have e := copyMoreX h (extraX y j)
  simp only [second,localX h,copyHeadX h,h (j+300) (by omega) (by omega),
    h (j+305) (by omega) (by omega),localMoreX h,e.1,e.2]

def side (z : Int) (b : Bool) := if b then z+250 else z
def stage : Bool → Frame
  | true => grow
  | false => again

theorem shape (z : Int) (b : Bool) :
    run (lane z b) 750=result (side z b) (stage b) := by
  cases b
  · rw [show (750:Nat)=375+375 from rfl,run_add]
    rfl
  change run (Window.start z grow) 750=result (z+250) grow
  rw [show (750:Nat)=375*1+375 from rfl,run_add,same,result,focus,Nat.mul_one]
  rfl

def last (b : Bool) := if b then prepared 4 else singleton

theorem piece (z : Int) (b : Bool) :
    second (run (lane z b) 750) (z+500)=last b := by
  let u := stage b
  let r := side z b
  have e : origin r u+250=z+500 := by
    cases b <;> simp only [r,u,side,stage,origin,shift,Bool.false_eq_true,↓reduceIte] <;> omega
  have g : Stock (result r u) (origin r u+250) false := by rw [←natural];apply replayStock
  have a := received r u
  have d := xOccupancy r u
  rw [e] at a d g
  rw [shape]
  change second (result r u) (z+500)=_
  simp only [second,a,d,clean g,vacant g,g 300 (by decide),g 305 (by decide)]
  cases b <;> rfl

theorem finalGroup {x : Row} {z : Int} {b : Bool} {bs : Word}
    (h : Ready x z (b::b::bs)) : both x z=Code.epoch (source [b,b]) 4 := by
  have k := within (head (tailReady h)) 750 (by decide) (z+pitch+500) (by omega) (by omega)
  have u : through (some b) (2*2+false.toNat) := by cases b <;> first | trivial | exact Nat.le_refl 4
  simp only [both,sampleLocal (head h) 2 false (by decide),localSecond k,piece]
  rw [show lane z b=Window.input z (some b) from rfl,orbit z _ _ _ u]
  cases b <;> rfl

theorem joined (u v : Word) :
    source (u++v)=append (source u) (source v).tape := by
  change (⟨Weave.slot true,Weave.input (decoded (u++v))⟩ : Config)=_
  rw [decoded,List.flatMap_append,Weave.input,List.flatMap_append];rfl

theorem fourFixed (b : Bool) : stable (source [b,b]) 4 := by
  intro i hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

theorem alignedPairs (bs : Word) : stable (source (twins bs)) 4 := by
  induction bs with
  | nil => exact empty _
  | cons b bs ih =>
    rw [show twins (b::bs)=[b,b]++twins bs from rfl,joined]
    exact fixed (fourFixed _) ih

theorem pairView {x : Row} {z : Int} {bs : Word} (h : Ready x z (twins bs)) :
    paired x z bs.length=Code.epoch (source (twins bs)) 4 := by
  induction bs generalizing z with
  | nil => rw [show twins []=[] from rfl,blank];rfl
  | cons b bs ih =>
    change Ready x z (b::b::twins bs) at h
    rw [show twins (b::bs)=[b,b]++twins bs from rfl,joined,
      together (fourFixed b) (alignedPairs bs) 4 (by decide),
      List.length_cons,paired,finalGroup h,ih (tailReady (tailReady h))]

def display (x : Row) (z : Int) (n k : Nat) (v : Bool) :=
  if k=2 then paired x z n else read x z k v (2*n)

theorem four (bs : Word) (z : Int) (k : Nat) (v : Bool) (l : 2*k+v.toNat≤4) :
    display (place z (twins bs)) z bs.length k v=
      iterateSource CTS.next (source (twins bs)) (Code.elapsed (source (twins bs)) (2*k+v.toNat)) := by
  rw [display]
  split
  · rename_i e
    rw [pairView (ready _ _),Code.source,show 2*k+v.toNat=4 by omega]
  rename_i e
  have m : (twins bs).length=2*bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [show twins (b::bs)=b::b::twins bs from rfl,List.length_cons,List.length_cons,
        ih,List.length_cons,Nat.mul_succ]
  rw [←m]
  exact three (twins bs) z k v (by cases v <;> simp at * <;> omega)

end Rule30.TrackSpool.Lanes
