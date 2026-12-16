import Rule30.DoubleRelayBobbinTrackPostTocsinSupport

/-! The waiting and return commands lie outside the first reply
cone. The ordinary four-sample receiver therefore works unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

def comparison (x : Row) : Row := fun j =>
  if j<162 then Mask.control 2 (j-162) else x j

variable {x y : Row} {v : Bool} {d : Order}

theorem segment (y : Row) (j : Int) (a : -180472≤j) (l : j<0) :
    Mask.control 2 j=post y j := by
  apply cut 0 l
  intro i p q
  apply cut 0 q
  intro t b c
  apply Direct.agrees (n:=51108) _ 482 642 Gate.patch Gate.edges _ _ c
  · intro r u s
    exact Stream.stencil Sink.program 0 3 y r s (by
      rw [←Stream.clock_eq,(Sink.clock false 3).1];omega)
  rw [show Courier.period 0=64360 by rfl] at p b
  omega

theorem prepared (h : gate x (post y) v) :
    Mask.Pin (Post.source (comparison x) 2) (Mask.control 2) true v := by
  obtain ⟨a,b,c,d,e⟩ := window h
  have s (j : Int) (l : 0≤j) : Post.source (comparison x) 2 j=view x 162 j := by
    rw [Post.source,view,comparison,if_neg (by omega),view]
    rfl
  refine ⟨?_,(s 0 (by decide)).trans a,(s 1 (by decide)).trans b,
    (s 2 (by decide)).trans c,(s 3 (by decide)).trans d,(s 4 (by decide)).trans e⟩
  intro j l
  rw [Post.source,view,comparison,if_pos (by omega),
    show (160:Int)+↑(2:Nat)+j-162=j by omega]

theorem same (h : gate x (post y) v) (j : Int) (l : -180310≤j) :
    comparison x j=x j := by
  rw [comparison]
  split
  next a =>
    have p := h.1 (j-162) (by omega)
    rw [view,show (162:Int)+(j-162)=j by omega] at p
    exact (segment y _ (by omega) (by omega)).trans p.symm
  rfl

theorem detected (h : gate x (post y) v) :
    Cue.First x 14521 ∧ run x 165389 (-884)=v := by
  have e := Cue.listen (n:=0) (prepared h) (by decide)
  rw [Bool.true_and] at e
  have f : Cue.Heard x 2 0 v := Cue.transport e (by
    intro t p
    change t≤165389 at p
    exact light_cone fun j l _ => same h j (by omega))
  exact ⟨f.1,f.2 0 (by decide)⟩

theorem waitFrom (h : gate x (post y) v) (e : Nat) (l : e≤14521) (s : Nat) :
    Cue.Break x e s ↔ s=14521 := Cue.later (detected h).1 l

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
