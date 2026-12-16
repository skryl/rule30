import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! Encode the entire finite tape state and stage counter in one natural number. The marker and every committed western bit remain directly accessible in the low field. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Writer
open Plan.Packed (pack pack_lt pack_bit)

def width (t : Tile) := 923+t.stop

def data (t : Tile) := pack (fun j => t.cord (fun _=>false) (37-↑j)) (width t)

/-- The low field contains the literal western tape, including its
newest pulse. The equal-width high field stores the stage counter.
A single leading one encodes the common field width. -/
def store (n : Nat) (t : Tile) :=
  2^(2*width t)+(2^width t*n+data t)

def span (z : Nat) := z.log2/2
def stage (z : Nat) := z%2^(2*span z)/2^span z

def tile (z : Nat) : Tile :=
  ⟨span z-923,fun j => z.testBit (37-j).toNat⟩

variable {t : Tile} {n : Nat} (l : n≤t.stop)
include l

private theorem short : 2^width t*n+data t<2^(2*width t) := by
  have h : data t<2^width t := pack_lt _ _
  have a : n+1≤2^width t :=
    Nat.le_trans (by unfold width;omega : n+1≤width t) (Nat.le_of_lt Nat.lt_two_pow_self)
  have e := Nat.mul_le_mul_left (2^width t) a
  rw [Nat.mul_succ] at e
  rw [Nat.two_mul,Nat.pow_add]
  omega

theorem length : (store n t).log2=2*width t := by
  have e := short l
  have p := Nat.two_pow_pos (2*width t)
  have h : store n t≠0 := by unfold store;omega
  have a : 2*width t≤(store n t).log2 := (Nat.le_log2 h).mpr (by unfold store;omega)
  have b : (store n t).log2<2*width t+1 := (Nat.log2_lt h).mpr (by
    rw [Nat.pow_succ,store];omega)
  omega

theorem space : span (store n t)=width t := by rw [span,length l];omega

theorem counter : stage (store n t)=n := by
  rw [stage,space l,store,Nat.add_mod_left,Nat.mod_eq_of_lt (short l),Nat.add_comm,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (show data t<2^width t
      from pack_lt _ _),Nat.zero_add]

omit l in
theorem low (i : Nat) (u : i<width t) :
    (store n t).testBit i=t.cord (fun _=>false) (37-↑i) := by
  rw [store,Nat.testBit_two_pow_add_gt (by omega : i<2*width t),
    Nat.testBit_two_pow_mul_add _ (show data t<2^width t from pack_lt _ _),if_pos u,
    data,pack_bit,decide_eq_true u,Bool.true_and]

theorem horizon : (tile (store n t)).stop=t.stop := by
  change span (store n t)-923=t.stop
  rw [space l,width];omega

theorem restored (east : Row) :
    (tile (store n t)).cord east=t.cord east := by
  funext i
  by_cases g : 38≤i
  · rw [Tile.header _ _ _ g,Tile.header _ _ _ g]
  have v : (tile (store n t)).edge=t.edge := by rw [Tile.edge,Tile.edge,horizon l]
  by_cases e : t.edge<i
  · rw [Tile.inside _ _ _ (by omega) (by omega)]
    change (store n t).testBit (37-i).toNat=t.cord east i
    rw [low _ (by unfold width;unfold Tile.edge at e;omega),
      show (37:Int)-↑(37-i).toNat=i by omega]
    exact t.west (x:=fun _=>false) (y:=east) (by omega)
  simp only [Tile.cord,v,if_neg g]
  split
  · rfl
  next a => rw [if_pos (show i=t.edge by omega),if_pos (show i=t.edge by omega)]

end Writer

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
