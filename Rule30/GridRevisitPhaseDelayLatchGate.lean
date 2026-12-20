import Rule30.GridRevisitPhaseDelayLatchGateCheck

/-!
All four clock states give a raw OR cell. The same site in the same
tick window also admits a one-cell diagnostic which resets both bits.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Gate
open HiddenFollow.Phase
open Bridge (Arrival)
open Wheel (Edge Lane)
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Relay (put)
open Ruler (frame)
open TagRelay.Sixteen
open Packet (Has evolve)
open Tap (Supply)

def Live (x : Row) (j : Int) (i : Fin 4) := Edge x j .a i ∧ Supply x j 30
def Pin (x : Row) (j : Int) (i : Fin 4) := Strip x j (size i) (head i) ∧ Supply x j 531
def bit (i : Fin 4) := i.val.testBit 0 || i.val.testBit 1

variable {x : Row} {j : Int} {i : Fin 4} {p t : Nat}

theorem Live.pin (h : Live x j i) : Pin (frame x 488) (j-1194) i := by
  have b := h.2.wait h.1.1 h.1.2.2
  have f : Has (view (frame x (Lane.a.offset i)) (j-1194)) 0
      (1194+(Lane.a.state i).width) (seed (Lane.a.state i) true) := by
    have g : Has (view (frame x (Lane.a.offset i)) (j-1194)) 0 1194
        (HiddenFollow.Phase.body true (Lane.a.state i).phase) := by
      intro r l
      rw [view,Int.zero_add]
      exact (b.head _ l).symm
    apply g.append
    intro r l
    rw [view,show j-1194+(0+↑(1194:Nat)+↑r)=j+↑r by omega]
    exact (h.1.2.1 r l).symm
  have z := ((Ending.begin f).advance (lead i).2.2).1
  have c : ∀u : Fin 4,Lane.a.offset u+age u=488 ∧
      488<Lane.a.offset u+(Lane.a.state u).cost true := by decide
  rw [Tap.plane,←Ruler.add,(c i).1] at z
  refine ⟨?_,?_⟩
  · intro r l
    have u := z _ l
    rw [view,Int.zero_add] at u
    exact u.symm
  have u := h.1.go (h.2 1)
  have g : ∀r,r<488 → Border (frame x r) (j-1194) (43+r) := by
    intro r l
    exact u.1 r (Nat.lt_trans l (c i).2)
  exact h.2.tail.wait g (by decide)

theorem Pin.raw (h : Pin x j i) : x (j+535)=bit i := by
  have z := h.1 535 (lead i).1
  rw [show j+↑(535:Nat)=j+535 by omega] at z
  exact z.trans (lead i).2.1

theorem Pin.supply (h : Pin x j i) (b : Bool) :
    Supply (put x (j+535) b) j 531 := by
  intro n
  exact (h.2 n).congr (by intro r l;rw [put,if_neg (by omega)])

theorem Pin.input (h : Pin x j i) (b : Bool) :
    Strip (put x (j+535) b) j (size i) (HiddenTile.Cascade.change (head i) 535 b) := by
  have e := HiddenTile.Cascade.edit h.1 535 b
  rwa [show j+↑(535:Nat)=j+535 by omega] at e

theorem Pin.off (h : Pin x j i) :
    Arrival (put x (j+535) false) j 531 .base 391 := by
  have u : Has (view (put x (j+535) false) j) 0 (size i)
      (HiddenTile.Cascade.change (head i) 535 false) := by
    intro r l
    rw [view,Int.zero_add]
    exact (h.input false r l).symm
  obtain ⟨g,z⟩ := (Ending.begin u).advance (lower i).2
  rw [Tap.plane] at g
  refine ⟨?_,?_,by decide⟩
  · intro t l
    refine ⟨_,?_,cleared (lower i).1 l⟩
    intro k b
    have y := z t l k b
    rw [Tap.plane] at y
    exact y
  intro k l
  have y := g k l
  rw [Int.zero_add] at y
  exact y.symm

theorem restore (h : Arrival x j p (Lane.a.state i) (t+Lane.a.offset i))
    (s : Supply x j p) (q : (p+t)%34=30) :
    Live (frame x t) j i := by
  refine ⟨⟨?_,?_,?_⟩,s.wait (fun r l => h.1 r (by omega)) q⟩
  · intro r l
    rw [←Ruler.add]
    exact (h.1 _ (by omega)).rephase (by change _=(30+r)%34;omega)
  · rw [←Ruler.add]
    exact h.2.1
  change (30+Lane.a.offset i)%34=_
  have := h.2.2
  omega

theorem Pin.reset (h : Pin x j i) :
    Live (frame (put x (j+535) false) 1288) (j-1194) 0 := by
  have e := h.off.go (h.supply false 1)
  rw [show distance (List.replicate 1 true)=1194 by rfl,
    show j-↑(1194:Nat)=j-1194 by omega] at e
  exact restore (t:=1288) (i:=0) e (h.supply false).tail (by decide)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Gate
