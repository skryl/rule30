import Rule30.BobbinRelayRailTwentyThreeStrikeGate

/-! A single passive head can find every first command. It follows a ray until the local alarm, then moves west for 186 ticks. Only its current position and a bounded countdown enter these moves. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

abbrev Head := Int × Fin 186

def localView (x : Row) (z : Int) : Row := fun j => x (z+j)
def heard (x : Row) (p : Head) := p.2.val==0 && alarm (localView x p.1)
def move (x : Row) (p : Head) : Head :=
  if p.2.val=0 then
    if alarm (localView x p.1) then (p.1-1,185) else (p.1+1,0)
  else (p.1-1,⟨p.2.val-1,by omega⟩)

def walk (x : Row) : Nat → Head
  | 0 => (-5,0)
  | t+1 => move (Rule30.run x t) (walk x t)

def reads (x : Row) (t : Nat) := heard (Rule30.run x t) (walk x t)
def onLane (x : Row) (i t : Nat) := walk x t=(pin i+↑t,0)

variable {x : Row} {a : Data} {i t v k : Nat}

theorem inspect (h : onLane x i t) :
    localView (Rule30.run x t) (walk x t).1=sample x i t := by
  funext j
  rw [localView,h]
  unfold sample frame
  dsimp only
  rw [show pin i+↑t+j=pin i+j+↑t by omega]

theorem openEar (h : onLane x i t) : reads x t=alarm (sample x i t) := by
  rw [reads,heard,inspect h,h]
  rfl

theorem travel (e : onLane x i v) (q : ∀r,v≤r → r<t → alarm (sample x i r)=false)
    (l : v≤t) : onLane x i t ∧ ∀r,v≤r → r<t → reads x r=false := by
  have g (r : Nat) (u : v≤r) (w : r≤t) : onLane x i r := by
    induction r with
    | zero => rwa [show v=0 by omega] at e
    | succ r ih =>
      by_cases f : v=r+1
      · exact f ▸ e
      have p := ih (by omega) (by omega)
      rw [onLane,walk,move,inspect p,q r (by omega) w,p]
      simp only [Fin.val_zero,if_true,Bool.false_eq_true,if_false,Int.natCast_add,
        Int.natCast_one,Int.add_assoc]
  exact ⟨g t l (by omega),fun r u w => (openEar (g r u (by omega))).trans (q r u w)⟩

theorem cross (e : onLane x i t) (h : reads x t=true) (r : Nat) (d : r<186) :
    walk x (t+1+r)=(pin i+↑t-1-↑r,⟨185-r,by omega⟩) := by
  induction r with
  | zero =>
    have w := (openEar e).symm.trans h
    rw [Nat.add_zero,walk,move,inspect e,w,e,Int.natCast_zero,Int.sub_zero]
    rfl
  | succ r ih =>
    rw [←Nat.add_assoc,walk,ih (by omega),move,if_neg (by dsimp;omega)]
    apply Prod.ext
    · dsimp only;omega
    · apply Fin.ext;dsimp only;omega

theorem hop (e : onLane x i t) (h : reads x t=true) :
    onLane x (i+1) (t+186) ∧ ∀r,t<r → r<t+186 → reads x r=false := by
  constructor
  · rw [onLane,show t+186=t+1+185 by omega,cross e h _ (by omega)]
    apply Prod.ext
    · dsimp only [pin];omega
    · rfl
  intro r l u
  rw [reads,heard,show r=t+1+(r-(t+1)) by omega,cross e h _ (by omega)]
  simp only [Bool.and_eq_false_imp,beq_iff_eq]
  intro z
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
