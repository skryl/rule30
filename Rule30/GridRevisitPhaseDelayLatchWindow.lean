import Rule30.GridRevisitPhaseDelayLatchCheck

/-!
Read a delay of exactly 34 ticks in one raw cell. Clearing just
that cell eliminates the delay at the outgoing boundary, even
though the eastern continuation and the entire next field stay
unchanged. The ordinary signal makes no such edit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenTile.Fir (view)
open Packet (Has evolve)
open Ruler (frame)
open TagRelay.Sixteen
open Bridge (Arrival)
open Tap (Supply)

def early (d : Bool) := if d then 454 else 488
def cost (d : Bool) := 391+34*d.toNat
def Window (x : Row) (j : Int) (d : Bool) :=
  Strip x (j+519) 17 (Rate.Rank.flag (!d)) ∧ Supply x j 531 ∧
  Arrival x j 531 .base (cost d) ∧ Arrival (put x (j+535) false) j 531 .base 391

variable {x : Row} {j : Int} {d : Bool}

theorem front (h : State.high.On x j) (p : Supply x j State.high.phase) :
    Has (view (frame x 454) (j-1194)) 0 651 preview := by
  have f : Has (view x (j-1194)) 0 1194 (HiddenFollow.Phase.body true State.high.phase) := by
    intro k l
    rw [view,Int.zero_add]
    exact (p.head k l).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) State.high.width State.high.code := by
    intro k l
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (h k l).symm
  have y := ((Ending.begin (f.append u)).advance preview_ok.1).1
  rwa [Tap.plane] at y

theorem erase (h : Has (view x j) 0 651 preview) :
    Arrival (put x (j+535) false) j 531 .base 391 := by
  have f : Has (view (put x (j+535) false) j) 0 651 clearedWord := by
    intro i l
    rw [clearedWord,HiddenTile.Cascade.change_bit,view,put,Int.zero_add]
    by_cases e : i=535
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega)]
    have u := h i l
    rwa [view,Int.zero_add] at u
  obtain ⟨a,b⟩ := (Ending.begin f).advance cleared_ok.2
  rw [Tap.plane] at a
  refine ⟨?_,?_,by decide⟩
  · intro k l
    refine ⟨evolve clearedWord k,?_,cleared cleared_ok.1 l⟩
    intro i u
    have z := b k l i u
    rw [Tap.plane] at z
    exact z
  intro i l
  have z := a i l
  rw [Int.zero_add] at z
  exact z.symm

theorem mark (d : Bool) (h : State.high.On x j) (p : Supply x j State.high.phase) :
    Strip (frame x (early d)) (j-1194+519) 17 (Rate.Rank.flag (!d)) := by
  cases d
  · rw [show j-1194+519=j-675 by omega]
    exact (Scan.written (s:=State.high) h p.head)
  intro i l
  have e := front h p (519+i) (by omega)
  rw [view,show j-1194+(0+↑(519+i:Nat))=j-1194+519+↑i by omega] at e
  exact e.symm.trans (preview_ok.2 ⟨i,l⟩)

theorem window (d : Bool) (h : State.high.On x j) (p : Supply x j State.high.phase) :
    Window (frame x (early d)) (j-1194) d := by
  obtain ⟨a,b⟩ := route h p.head (verified .high true)
  rw [show span true=1194 by rfl,show State.high.cost true=879 by rfl] at a b
  have c : early d+cost d=879 := by cases d <;> decide
  have q : Arrival (frame x (early d)) (j-1194) 531 .base (cost d) := by
    refine ⟨?_,?_,by cases d <;> decide⟩
    · intro i l
      rw [←Ruler.add]
      exact (b _ (by omega)).rephase (by cases d <;> simp [early,State.phase] <;> omega)
    rw [←Ruler.add,c]
    exact a
  refine ⟨mark d h p,p.tail.wait (fun i l => b i (by omega)) (by cases d <;> decide),q,?_⟩
  cases d
  · have e := mark false h p 16 (by decide)
    rw [show j-1194+519+↑(16:Nat)=j-1194+535 by omega] at e
    have z : put (frame x (early false)) (j-1194+535) false=frame x (early false) := by
      funext r
      rw [put]
      split
      · subst r;exact (e.trans (by decide)).symm
      rfl
    rw [z]
    exact q
  exact erase (front h p)

theorem Window.raw (h : Window x j d) : x (j+535)=d := by
  have z := h.1 16 (by decide)
  rw [show j+519+↑(16:Nat)=j+535 by omega] at z
  exact z.trans (by cases d <;> decide)

theorem next (a : Arrival x j 531 .base (cost d)) (p : Supply x j 531) :
    Window (frame x 1776) (j-2388) d := by
  obtain ⟨u,w⟩ := (p.wait a.1 a.2.2).step a.2.1
  have e := window d u w
  rw [←Ruler.add,←Ruler.add,show cost d+(State.base.cost true+early d)=1776 by cases d <;> decide,
    show span true=1194 by rfl,show j-↑(1194:Nat)-1194=j-2388 by omega] at e
  exact e

theorem Window.repeat (h : Window x j d) (n : Nat) :
    Window (frame x (1776*n)) (j-2388*↑n) d := by
  induction n with
  | zero => simpa [Ruler.origin] using h
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add,show j-2388*↑(n+1:Nat)=j-2388*↑n-2388 by omega]
    exact next ih.2.2.1 ih.2.1

theorem Window.reset (h : Window x j d) :
    Window (frame (put x (j+535) false) 1776) (j-2388) false := by
  apply next h.2.2.2
  intro n
  exact (h.2.1 n).congr (by intro i l;rw [put,if_neg (by omega)])

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
