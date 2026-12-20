import Rule30.BobbinRelayRailTwinStageRaceOpposedTwiceControls

/-!
The reference counts are compiled by affine formulas and inverse
scans, with no conditional selection of the answer. The finite
prefix depends on the operands. In particular, the phase used here
varies with J to support consecutive values, including zero and one.
The western period and both controls' physical coordinates are fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Family

def pre (i j : Nat) := 30*i+50*j
def post (N i j : Nat) := 23*(N-i)+41*(N-j)
def depth (N j : Nat) := 1920*N+10-81*j
def front (N i : Nat) := 12096*N+67+303*i
def width (N i j : Nat) := cut (pre i j) (post N i j)
def tape (N i j : Nat) := Rec.concat
  (passes (east false true (pre i j)) (15*depth N j+2)) (width N i j) (Keep.stock tail)
def initial (N i j : Nat) := start (tape N i j) (width N i j)

variable {N i j r k : Nat}

theorem supply (N i j : Nat) : drop (tape N i j) (width N i j)=Keep.stock tail :=
  Rec.tail _ _ _

theorem size (N i j : Nat) : 2≤width N i j := large _ _
theorem good (N i : Nat) : 0<front N i := by unfold front;omega

theorem square (u : i≤N) (v : j≤N) :
    Joint (steps (tape N i j) 2) (width N i j) (front N i) j false := by
  have a : Turn.front false (pre i j) (post N i j)+depth N j=front N i := by
    simp [Turn.front,Turn.speed,pre,post,depth,front]
    omega
  have b : Turn.back true (pre i j) (post N i j)=depth N j+j := by
    simp [Turn.back,Stage.rate,pre,post,depth]
    omega
  have h := prepared (size N i j) (Turn.always false true (pre i j) (post N i j))
    (r:=depth N j) (by rw [b];omega) tail
  rw [a,b,Nat.add_sub_cancel_left] at h
  refine Opposed.transport (size N i j) (through ?_ 2) h
  intro r l
  rw [retime,tape,Rec.concat,Rec.concat,if_pos l,if_pos l]
  rfl

theorem controls (u : i≤N) (v : j≤N) :
    let y := initial N i j
    Rule30.run y 1 2=(j==1) ∧ Rule30.run y 2 2=(j != 1) ∧
    Rule30.run y 556 5649=(j==0) ∧ Rule30.run y 557 5649=(j==0) ∧
    Rule30.run y 557 5648=(j==0) := by
  obtain ⟨_,p,q⟩ := Twice.first (size _ _ _) (good _ _) (square u v) (supply N i j)
  exact ⟨p,q,(second (size _ _ _) (square u v) (supply N i j)).2⟩

theorem read (u : i≤N) (v : j≤N) (l : k≤output (front N i) j) (r : Nat) :
    Rule30.run (initial N i j) (tick k+180*r) (site k-88*↑r)=(k != output (front N i) j) :=
  repeatRead (size _ _ _) (good _ _) (square u v) (supply N i j) l r

theorem experiment (u : i≤N) (v : j≤N) (b c : Bool) (l : r≤choose (front N i) b c) :
    diagnostic (initial N i j) b c r=(r != choose (front N i) b c) :=
  trial (size _ _ _) (good _ _) (square u v) (supply N i j) b c l

theorem fixed (N i j r : Nat) : initial N i j (-↑r)=Drain.stock Drain.base r :=
  westFixed _ _ _

theorem periodic (N i j r : Nat) :
    initial N i j (-↑(268+r))=initial N i j (-↑r) :=
  (fixed _ _ _ _).trans ((congrFun stableStock r).trans (fixed _ _ _ _).symm)

end Family
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
