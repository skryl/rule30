import Rule30.GridRevisitPhaseDelayLatchGate

/-!
Writing a high over the generated zero reshapes the pulse. Its next
report is already high, but the ordinary protocol is recovered only
after the second pair of plates. The three certificates preserve
arbitrary eastern continuations throughout.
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

def Segment (x : Row) (j : Int) (p t n v : Nat) :=
  (∀r,r<t → Border (frame x r) j (p+r)) ∧ Has (view (frame x t) j) 0 n v

variable {x : Row} {j : Int} {p t n v u m w a : Nat}

theorem segment
    (g : Has (frame (view x j) t) 0 n v ∧
      ∀b,b<t → ∀i : Nat,i<2 → frame (view x j) b i=(evolve a b).testBit i)
    (h : HiddenFollow.Phase.clear t p a=true) : Segment x j p t n v := by
  rw [Tap.plane] at g
  refine ⟨?_,g.1⟩
  intro r l
  refine ⟨_,?_,cleared h l⟩
  intro k b
  have y := g.2 r l k b
  rw [Tap.plane] at y
  exact y

theorem Segment.append (s : Segment x j p t n v)
    (h : Segment (frame x t) j (p+t) u m w) :
    Segment x j p (t+u) m w := by
  refine ⟨?_,by rw [Ruler.add];exact h.2⟩
  intro r l
  by_cases b : r<t
  · exact s.1 r b
  have q := h.1 (r-t) (by omega)
  rwa [←Ruler.add,Nat.add_sub_of_le (by omega),show p+t+(r-t)=p+r by omega] at q

set_option exponentiation.threshold 3200

theorem Pin.seed (h : Pin x j 0) :
    Has (view (put x (j+535) true) (j-2388)) 0 (2388+size 0) raised := by
  have e := h.supply true
  have g := HiddenTile.Pace.join e.head (h.input true) (parts true 531).1
  have z := HiddenTile.Pace.join e.tail.head g (parts true 544).1
  rw [show j-↑(span true)-↑(span true)=j-2388 by rw [show span true=1194 by rfl];omega] at z
  have eq : 2^1194*(2^1194*HiddenTile.Cascade.change (head 0) 535 true+
      HiddenFollow.Phase.body true 531)+HiddenFollow.Phase.body true 544=raised := by decide +kernel
  intro r l
  rw [view,Int.zero_add,←eq]
  exact (z r l).symm

theorem Pin.raised (h : Pin x j 0) :
    Segment (put x (j+535) true) (j-2388) 557 1776 621 next := by
  have g := segment ((Ending.begin h.seed).advance upper₀.2) upper₀.1
  have e := (Eight.begin g.2).advance upper₁.2.2
  exact g.append (segment e upper₁.2.1)

theorem Pin.high (h : Pin x j 0) :
    frame (put x (j+535) true) 1776 (j-2388+535)=true := by
  have e := h.raised.2 535 (by decide)
  rw [view,show j-2388+(0+↑(535:Nat))=j-2388+535 by omega] at e
  exact e.symm.trans upper₁.1

theorem Pin.on (h : Pin x j 0) :
    Arrival (put x (j+535) true) (j-2388) 557 .base 2201 := by
  have y := h.raised
  have u := y.append (segment ((Ending.begin y.2).advance upper₂.2) upper₂.1)
  refine ⟨u.1,?_,by decide⟩
  intro r l
  have z := u.2 r l
  rw [Int.zero_add] at z
  exact z.symm

theorem Pin.set (h : Pin x j 0) :
    Live (frame (put x (j+535) true) 3064) (j-3582) 2 := by
  have g : Supply (put x (j+535) true) (j-2388) 557 := by
    have b := (h.supply true).tail.tail
    rw [show j-↑(span true)-↑(span true)=j-2388 by rw [show span true=1194 by rfl];omega] at b
    exact b
  have e := h.on.go (g 1)
  rw [show distance (List.replicate 1 true)=1194 by rfl,
    show j-2388-↑(1194:Nat)=j-3582 by omega] at e
  have z := g.tail
  rw [show j-2388-↑(span true)=j-3582 by rw [show span true=1194 by rfl];omega] at z
  exact restore (t:=3064) (i:=2) e z (by decide)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Gate
