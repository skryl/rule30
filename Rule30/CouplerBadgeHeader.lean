import Rule30.CouplerBadgeCheck

/-! Add the signature to the east end of any raw header. An
unrelated clock phase cannot convert one input into another.
All sites west of the signature are free. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)

def packet (w u : Word) := w ++ (tag u).reverse

def endAt (w : Word) := (↑w.length:Int)+1

theorem initial (w u : Word) :
    Holds (slide (train (packet w u)).seed (endAt (packet w u))) (tag u) := by
  intro i a
  let v := packet w u
  have z : v.length=w.length+(tag u).length := by simp [v,packet]
  rw [slide,endAt]
  change HeadSplit.header v.length (Watched.pack v) (i+(↑v.length+1))=top (tag u) i
  rcases Int.lt_trichotomy i 0 with l|rfl|l
  · rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),Watched.pack_bit,top,
      if_neg (by omega),if_pos l]
    unfold v packet
    rw [List.getElem?_append_right (by rw [List.length_append,List.length_reverse];omega),
      List.getElem?_reverse' (j:=(-i-1).toNat) (by rw [List.length_append,List.length_reverse];omega)]
  · rw [high,HeadSplit.header,if_pos (by omega)]
  rw [pale _ _ l,HeadSplit.above _ _ _ (by omega)]

theorem origin (w u : Word) :
    At (rawOrigin (packet w u)).x (endAt (packet w u)) u 1 := by
  let b := train (packet w u)
  have q : ∀x : Row,∀d : Int,slide (frame x 1) d=frame (slide x d) 1 := by
    intro x d
    funext i
    rw [slide,frame,frame,slideRun,slide,show i+d+↑(1:Nat)=i+↑(1:Nat)+d by omega]
  rw [At,show (rawOrigin (packet w u)).x=frame b.seed 1 from rfl,q]
  exact same.next (initial w u) _

theorem preserved {x : Row} (w u : Word)
    (e : ∀i≥0,x i=(rawOrigin (packet w u)).x i) : At x (endAt (packet w u)) u 1 := by
  intro i r
  rw [slide,e _ (by unfold endAt packet;rw [List.length_append,List.length_reverse];omega)]
  exact origin w u i r

end Rule30.Coupler.Badge
