import Rule30.TrackSpoolBundle

/-! Every finite input, every requested depth. One installation
accounts for all 2d+3 passes at that depth. The family repeats each
source pair 2^d times and uses one period-five control site per
input bit. Different depths require different initial separations. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def clock (d k : Nat) (y : Bool) := date (live d k) y
def sections (x : Row) (d k : Nat) (y : Bool) (z : Int) : Nat → Word
  | 0 => []
  | n+1 => tapeAt x z (live d k) (cold d k) y ++ sections x d k y (z+pitch d) n
def read (x : Row) (d k : Nat) (y : Bool) (z : Int) (n : Nat) : Window.Config :=
  ⟨Weave.slot (x (phaseAt z (live d k) y)),sections x d k y z n⟩

theorem collect {x : Row} {d k : Nat} {z : Int} {bs : Word}
    (h : Ready x d z bs) (l : k≤d+1) (y : Bool) :
    sections (run x (clock d k y)) d k y z bs.length=Lanes.text true y (word d k bs) := by
  induction bs generalizing z with
  | nil => cases y <;> rfl
  | cons b bs ih =>
    have p := congrArg CTS.Config.tape (projection (displayed (first h) l y))
    change tapeAt (run x (clock d k y)) z (live d k) (cold d k) y=
      Lanes.text true y (piece d k b) at p
    rw [List.length_cons,sections,p,ih (rest h),word,word,List.flatMap_cons,Lanes.text_append]

theorem showAll {x : Row} {d k : Nat} {z : Int} {bs : Word}
    (h : Ready x d z bs) (q : bs≠[]) (l : k≤d+1) (y : Bool) :
    read (run x (clock d k y)) d k y z bs.length=Code.epoch (source d bs) (2*k+y.toNat) := by
  rw [read,collect h l,tape _ _ l]
  have p : run x (clock d k y) (phaseAt z (live d k) y)=true := by
    cases bs with
    | nil => contradiction
    | cons b bs => exact (displayed (first h) l y).phase
  rw [p]

theorem turns (bs : Word) (q : bs≠[]) (d k : Nat) (l : k≤d+1) (y : Bool) (z : Int) :
    read (run (install d z bs) (clock d k y)) d k y z bs.length=
      iterateSource CTS.next (source d bs) (Code.elapsed (source d bs) (2*k+y.toNat)) := by
  rw [showAll (ready _ _ _) q l,Code.source]

theorem increasing (d k : Nat) :
    clock d k false<clock d k true ∧ clock d k true<clock d (k+1) false := by
  unfold clock
  rw [twice]
  exact dates (sizes _ _).1

theorem through (bs : Word) (q : bs≠[]) (d e : Nat) (l : e≤2*d+3) (z : Int) :
    let k := e/2
    let y := decide (e%2=1)
    read (run (install d z bs) (clock d k y)) d k y z bs.length=
      iterateSource CTS.next (source d bs) (Code.elapsed (source d bs) e) := by
  dsimp only
  rw [turns _ q d (e/2) (by omega)]
  have u : 2*(e/2)+(decide (e%2=1)).toNat=e := by
    by_cases p : e%2=1
    · rw [decide_eq_true p,Bool.toNat_true];omega
    rw [decide_eq_false p,Bool.toNat_false];omega
  rw [u]

theorem oneLive (d k : Nat) :
    Code.epoch (source d [true]) (2*k)=prepared (live d k) := by
  induction k with
  | zero =>
    rw [show 2*0=0 from rfl,Code.epoch,source,word,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,piece,if_pos rfl];rfl
  | succ k ih => rw [Nat.mul_succ,Code.epoch,Code.epoch,ih,TrackSpool.returned,twice]

theorem forever (d k : Nat) (y : Bool) (z : Int) :
    projected (run (Front.initial z true) (clock d k y)) z (live d k) (cold d k) y=
      Code.epoch (source d [true]) (2*k+y.toNat) := by
  have g := (sizes d k).2.2
  have p := projection (ordinary z true (live d k) (cold d k) (by omega) y)
  change projected (Front.row z true (boundary (live d k) y)) z _ _ y=_
  rw [p,if_pos rfl]
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,oneLive];rfl
  rw [Bool.toNat_true,Code.epoch,oneLive,prepared,Weave.first];rfl

end Rule30.TrackSpool.Depth
