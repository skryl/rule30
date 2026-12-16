import Rule30.CopperTrackVeto

/-! The first, unreported trial has the same two actual tap values and its own ordinary blank-corridor crossing. No cell is changed at either trial. -/
namespace Rule30.Copper.Track.Fixture
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)
variable (z₀ : Fixture)
theorem loc (u v : Word) (d : Bool) (e : z₀.path=u++d::v) :
    (sender z₀).tap (z₀.index+1+u.length)=
      ↑(Atlas.depth (bank (sample z₀) u) (d::v))-(-origin z₀) := by
  have h := Atlas.rank (sample z₀) u v d
  rw [←e] at h
  let j := z₀.index+1+u.length
  let r := Atlas.depth (bank (sample z₀) u) (d::v)
  let a₀ := origin z₀
  have l : 0<r := h.1
  have f : Rightmost (frame (stage z₀).x (period z₀*2^j)) (stage z₀).x ↑r := by
    rw [show period z₀*2^j=(sample z₀).period*2^u.length by
      unfold j;rw [Nat.pow_add,←Nat.mul_assoc];rfl]
    exact h.2.2
  have y : (sender z₀).tap j=↑r-(-a₀) := by
    apply rayPosition z₀ (t:=book z₀)
    apply GuardMeet.transfer (shiftFlip f (-a₀))
    intro i k
    rw [old z₀ _ (show a₀<i by omega),Copper.place,
      show -a₀+i=i-a₀ by omega]
  exact y

theorem corridor (v : Word) (e : z₀.path=z₀.a::(!z₀.b)::v) :
    let c := sender z₀
    let y := c.row (strobe z₀ z₀.index)
    Dart.Band y (c.tap (z₀.index+2)) (c.tap (z₀.index+1)) z₀.a z₀.b := by
  have g := z₀.raw [] ((!z₀.b)::v) z₀.a e
  have l : z₀.path=[z₀.a]++(!z₀.b)::v := e
  have h := z₀.raw [z₀.a] v (!z₀.b) l
  refine ⟨g.2,h.2,?_⟩
  intro i u t
  have r : (sender z₀).tap (z₀.index+1)=
      ↑(Atlas.depth (sample z₀) (z₀.a::(!z₀.b)::v))-(-origin z₀) :=
    z₀.loc [] _ _ e
  have s : (sender z₀).tap (z₀.index+2)=
      ↑(Atlas.depth (Atlas.extend (sample z₀) z₀.a) ((!z₀.b)::v))-(-origin z₀) :=
    z₀.loc [z₀.a] _ _ l
  rw [s] at u
  rw [r,Atlas.depth] at t
  change frame z₀.seed z₀.book i=false
  rw [old z₀ _ (by omega),stage,e,bank,prior _ _ _ (by omega)]
  change Dart.lane (sample z₀) z₀.a (0-↑(Dart.distance (sample z₀) z₀.a)+
    (i-origin z₀-↑(Atlas.depth (Atlas.extend (sample z₀) z₀.a) ((!z₀.b)::v))))=false
  rw [Dart.lane,if_neg (by omega),if_neg (by omega)]

def left := z₀.sender.tap (z₀.index+2)+↑z₀.book
def right := z₀.sender.tap (z₀.index+1)+↑z₀.book
def gap := (z₀.right-z₀.left).toNat

theorem distance : z₀.left=z₀.right-↑z₀.gap ∧ 0<z₀.gap := by
  have h : z₀.sender.tap (z₀.index+2)<z₀.sender.tap (z₀.index+1) := z₀.sender.decrease _
  unfold gap right left;omega

theorem meeting (v : Word) (e : z₀.path=z₀.a::(!z₀.b)::v) (t : Nat) (l : 2*t<z₀.gap) :
    Dart.Band (run z₀.seed (z₀.book+t)) (z₀.left+↑t) (z₀.right-↑t) z₀.a z₀.b := by
  obtain ⟨r,s,h⟩ := z₀.corridor v e
  have q : Dart.Band (Copper.place (run z₀.seed z₀.book) z₀.right) (0-↑z₀.gap) 0 z₀.a z₀.b := by
    refine ⟨?_,?_,?_⟩
    · rw [Copper.place,Int.add_zero];exact r
    · rw [Copper.place,show z₀.right+(0-↑z₀.gap)=z₀.left by have := z₀.distance;omega]
      exact s
    intro i u j
    have a := z₀.distance
    unfold left right at a
    have m := h (z₀.right+i-↑z₀.book) (by unfold right;omega) (by unfold right;omega)
    change run z₀.seed z₀.book (z₀.right+i-↑z₀.book+↑z₀.book)=false at m
    rw [Int.sub_add_cancel] at m
    exact m
  obtain ⟨a,b,d⟩ := Dart.passage q t l
  rw [run_add]
  rw [Copper.translate,show z₀.right+(0-↑t)=z₀.right-↑t by omega] at a
  rw [Copper.translate,show z₀.right+(0-↑z₀.gap+↑t)=z₀.left+↑t by
    have := z₀.distance;omega] at b
  refine ⟨a,b,?_⟩
  intro i u j
  have y := z₀.distance
  have m := d (i-z₀.right) (by omega) (by omega)
  rwa [Copper.translate,show z₀.right+(i-z₀.right)=i by omega] at m

end Rule30.Copper.Track.Fixture
