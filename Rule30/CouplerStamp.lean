import Rule30.CouplerSealPath

/-! A marker in the one-step Track header. At the origin the
bits at offsets zero, one and three are high. At another
eight-site alignment with enough literal data they cannot
all be high, for any program or attached payload. -/
namespace Rule30.Coupler.Stamp
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit east
open Queue (launch)
open Queue.Fast (Clock)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Current (yard setup encode clock epoch boot offset)
open QueueVeto.FuseLine (path front ribbon)
open Queue.Flare (center phase same)
open Queue.Flare.Mill (slide slideRun)
open Center.Reverse (word short)
open Ruler (frame)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false
open Queue.Fast (raw)
open Queue.Flare.Focus (rawOrigin power room orderOf)
open Chorus (east led)
open Seal (leader tail label code tip record)
open Track.Shape (payload_length)

def fields (Q : Word) := Q.flatMap Track.Shape.bit ++ tail
def padded (w : Word) : Word := true :: (w ++ [true])

theorem size (Q : Word) : (raw (prog Q)).length=8*Q.length+56 :=
  (Queue.Fast.size (List.ofFn (prog Q).rules)).symm.trans (Track.Shape.total Q)

theorem endPos (Q : Word) : east Q=8*↑Q.length+57 := by
  rw [Chorus.east,size];omega

private theorem literal (w : Word) (i : Nat) (h : i≤w.length+1) :
    HeadSplit.header w.length (Watched.pack w) i=((padded w)[i]?).getD false := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases e : i<w.length
    · rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),Watched.pack_bit,
        show (↑(i+1:Nat)-1 : Int).toNat=i by omega]
      simp only [padded,List.getElem?_cons_succ,List.getElem?_append_left e]
    have g : i=w.length := by omega
    rw [HeadSplit.header,if_pos (by omega)]
    simp [padded,g,List.getElem?_append_right]

def on (w : Word) (i : Nat) :=
  localRule (((padded w)[i]?).getD false)
    (((padded w)[i+1]?).getD false) (((padded w)[i+2]?).getD false)

theorem value (Q : Word) (i : Nat) (h : i+1≤8*Q.length+56) :
    yard Q i=on (leader ++ fields Q) i := by
  let w := raw (prog Q)
  let x := HeadSplit.header w.length (Watched.pack w)
  have z : i+1≤w.length := by rw [show w=raw (prog Q) from rfl,size];omega
  rw [Current.header _ _ (by omega)]
  change localRule (x (↑i+1-1)) (x (↑i+1)) (x (↑i+1+1))=_
  rw [Int.add_sub_cancel,show (↑i+1+1:Int)=↑(i+2:Nat) by omega,
    show (↑i+1:Int)=↑(i+1:Nat) by omega]
  unfold x
  rw [literal _ _ (by omega),literal _ _ (by omega),literal _ _ (by omega),
    show w=leader ++ fields Q from Seal.header Q]
  rfl

private theorem early (Q : Word) (i : Nat) (l : i<52) :
    (padded (leader ++ fields Q))[i]?=(padded leader)[i]? := by
  cases i with
  | zero => rfl
  | succ i =>
    have e : leader.length=52 := rfl
    simp only [padded,List.getElem?_cons_succ,
      List.getElem?_append_left (show i<(leader ++ fields Q).length by rw [List.length_append];omega),
      List.getElem?_append_left (show i<leader.length by omega)]

theorem front (Q : Word) (i : Nat) (l : i≤49) :
    yard Q i=on leader i := by
  rw [value _ _ (by omega),on,early _ _ (by omega),early _ _ (by omega),early _ _ (by omega)]
  rfl

end Rule30.Coupler.Stamp
