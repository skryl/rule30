import Rule30.DoubleRelayBobbinTrackQuietAnchorVaneRoll

/-! Only the lower digit word and launch geometry are used
for the controller. The active operand b is a raw initial bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Motion.Vault.Ray (Report walk)
open Counter (tap)
open HeadBeacon (status)
set_option Elab.async false
open Watched.Control
open Watched.Control.Motion.Vault.Ray (readout letter walked)
open Watched.Control.FeedRail renaming shift → railShift
open Fork (source budget due tip)

def high (n d : Nat) := source n d+↑(2*n:Nat)
def slide (u : Word) (n d : Nat) := high n d-↑(position u)
def data (u : Word) (b : Bool) (n : Nat) :=
  Plan.Packed.pack (fun i => bank u b (↑(position u)-↑(2*n:Nat)+↑i)) (2*n+1)
def west (u : Word) (n d : Nat) := Fork.west n d (data u false n)
def install (u : Word) (b : Bool) (n d : Nat) :=
  railShift (Fork.origin n d) (build (west u n d) (data u b n))
def encode (f : Word → Word) (g : Word → Bool) (n d : Code Nat) :=
  FeedRail.encoding (fun w => Fork.origin (n w) (d w))
    (fun w => Fork.extent (n w) (d w)) (fun w => west (f w) (n w) (d w))
    (fun w => data (f w) (g w) (n w))

variable (u : Word) (a b : Bool) (n d : Nat)
local notation "H" => position u
local notation "I" => high n d
local notation "S" => source n d
local notation "X" => data u b n
local notation "Z" => install u b n d

theorem stored (i : Nat) :
    (X).testBit i=bank u b (↑H-↑(2*n:Nat)+↑i) := by
  rw [data,Plan.Packed.pack_bit]
  by_cases f : i<2*n+1
  · rw [decide_eq_true f,Bool.true_and]
  rw [decide_eq_false f,Bool.false_and,blank _ _ _ (by omega)]

theorem lower : data u a n%2^(2*n)=X%2^(2*n) := by
  apply Watched.Match.clip
  intro i l
  rw [stored,stored,agree _ a b _ (by omega)]

theorem prior (i : Nat) (l : i<n) :
    readout (data u a n) i=readout X i := by
  rw [readout,readout,letter,letter,walked (lower u a b n) _ _ (by omega),
    walked (lower u a b n) _ _ (by omega)]

theorem same : Z=Fork.row n d X := by
  rw [install,west,Fork.row,Fork.prior (prior u false b n)]

theorem encoded (f : Word → Word) (g : Word → Bool) (ns ds : Code Nat) (w : Word)
    (h : (ns w+ds w)%2=0) :
    (encode f g ns ds).row w=install (f w) (g w) (ns w) (ds w) :=
  FeedRail.encoded _ _ _ _ w (Fork.table h _)

theorem stock (j : Int) (l : S≤j) : Z j=bank u b (j-slide u n d) := by
  obtain ⟨i,rfl⟩ : ∃i : Nat,j=S+↑i := ⟨(j-S).toNat,by omega⟩
  rw [install,railShift,show S+↑i-↑(Fork.origin n d)=1+↑i by unfold source;omega,
    Watched.Control.right,stored,slide,high]
  congr 1
  omega

theorem pin : Z I=b := by
  rw [stock _ _ _ _ _ (by unfold high;omega),slide,show I-(I-↑H)=↑H by omega,read]

theorem outside (j : Int) (e : j≠I) :
    install u a n d j=Z j := by
  by_cases l : S≤j
  · rw [stock _ _ _ _ j l,stock _ _ _ _ j l]
    rcases show j<I ∨ I<j by omega with f|f
    · exact agree _ _ _ _ (by unfold slide;omega)
    rw [blank _ _ _ (by unfold slide;omega),blank _ _ _ (by unfold slide;omega)]
  rw [install,install,railShift,railShift,build,build]
  unfold source at l
  rw [if_pos (by omega),if_pos (by omega)]

theorem change : Fork.hit (install u a n d) I b=install u (a ^^ b) n d := by
  funext j
  by_cases e : j=I
  · rw [e,Fork.at_site,pin,pin]
  rw [Fork.hit,if_neg e,outside u a (a ^^ b) n d j e]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
