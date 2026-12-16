import Rule30.DoubleRelayBobbinTrackQuietAnchorWaveGate

/-! Width-only west. Changing either input digit changes a
single site of the physical initial row for arbitrary upper data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false
open Watched.Control (build Rail Code)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)

def row (k d : Nat) (a b : Bool) (z : Nat) := Fork.row (depth k) d (seed k a b z)
def portA (k d : Nat) := Fork.source (depth k) d+↑(2*depth k-9:Nat)
def portB (k d : Nat) := Fork.source (depth k) d+↑(2*depth k-2:Nat)
def meet (k d : Nat) : Int := Fork.source (depth k) d+↑(depth k)
def encode (k d : Nat) (x : Code Nat) := Watched.Control.FeedRail.encoding
  (fun _ => Fork.origin (depth k) d) (fun _ => Fork.extent (depth k) d)
  (fun _ => Fork.west (depth k) d 2) x

variable (k d : Nat) (a b : Bool) (z : Nat)
local notation "N" => depth k
local notation "X" => seed k a b z
local notation "Z" => row k d a b z
local notation "J" => meet k d
local notation "A" => portA k d
local notation "B" => portB k d
local notation "V" => law a b

theorem fixed : row k d a b z=railShift (Fork.origin N d) (build (Fork.west N d 2) X) := by
  rw [row,Fork.row,blind]

theorem encoded (x : Code Nat) (w : Word) (even : d%2=0) (h : x w=X) :
    (encode k d x).row w=Z := by
  have p : (N+d)%2=0 := by unfold depth sweep;omega
  rw [fixed,encode,Watched.Control.FeedRail.encoded _ _ _ _ _ (Fork.table p 2),h]

theorem pins (j : Nat) : Z (Fork.source N d+↑j)=(seed k a b z).testBit j := by
  have g := Fork.upper N d X 0 j
  rw [Int.natCast_zero,Int.add_zero] at g
  exact g

theorem positions_raw : A+7=B ∧ Z A=a ∧ Z B=b := by
  have h : 16≤N := by unfold depth sweep;omega
  rw [portA,portB,pins,pins,data,data]
  rw [if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),if_pos rfl]
  exact ⟨by omega,rfl,rfl⟩

theorem outside (c e : Bool) (i : Int) (l : i≠A) (r : i≠B) :
    Z i=row k d c e z i := by
  by_cases p : i<Fork.source N d
  · rw [fixed,fixed,railShift,railShift,build,build]
    unfold Fork.source at p
    rw [if_pos (by omega),if_pos (by omega)]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=Fork.source N d+↑j := ⟨(i-Fork.source N d).toNat,by omega⟩
  unfold portA at l
  unfold portB at r
  have g : j≠2*N-9 := by omega
  have h : j≠2*N-2 := by omega
  rw [pins,pins,data,data]
  simp only [if_neg g,if_neg h]

theorem aligned : J=↑(d+230+Watched.Control.Motion.distance (Fork.budget N d)) := by
  rw [meet,Fork.align,Fork.tip,(Fork.size _).1]
  omega

theorem gate :
    run Z (N-1) (J-1)=true ∧ run Z (N-1) J= !b ∧ run Z (N-1) (J+1)=a ∧
      run Z N J=V := by
  have g (i : Nat) : run Z (N-1) (J-1+↑i)=(walk X (turn k)).testBit i := by
    rw [show N-1=turn k by unfold depth turn;omega,
      show J-1+↑i=Fork.source N d+↑i+↑(turn k) by unfold meet depth turn;omega]
    exact Fork.upper _ _ _ _ _
  obtain ⟨u,v,w⟩ := operands k a b z
  refine ⟨?_,?_,?_,?_⟩
  · simpa using (g 0).trans u
  · simpa using (g 1).trans v
  · rw [show J+1=J-1+↑(2:Nat) by omega,g,w]
  rw [meet,show Fork.source N d+↑N=Fork.source N d+↑(0:Nat)+↑N by omega]
  exact (Fork.upper _ _ _ _ _).trans (result k a b z)

theorem output : Report Z (Fork.due N d) V := by
  rw [←result k a b z]
  exact Fork.report _ _ _

theorem decision : Watched.alarm.eventually Z ↔ a=false ∧ b=true := by
  rw [row,Fork.forward,result]
  simp [law]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
