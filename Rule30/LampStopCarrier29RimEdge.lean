import Rule30.LampStopCarrier29RimIdle
import Rule30.LampStopCarrier29RimGate

/-! The same open carrier repeatedly propagates the two possible low digits, regardless of the later trits. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

structure Edge (x : Row) (n p t : Nat) (q : Trace) : Prop where
  aligned : (p+t)%58=0
  prior : ∀r<t,trit x n r=mode (p+r)
  emit : Shows (frame x t) n q

def Stock (x : Row) (n p : Nat) :=
  ∀j : Nat, Slot x (n+293*j) (p+9*j) .cell

variable {x : Row} {n p t r j k d : Nat} {v u : Trace}

theorem rise (h : ∀r<t,trit x n r=mode (p+r)) (e : (p+t)%58=j%58)
    (f : (j+d)%58=0) (g : Shows (frame x t) n (march j d++v)) :
    Edge x n p (t+d) v := by
  unfold march at g
  refine ⟨by omega,?_,?_⟩
  · intro a l
    by_cases c : a<t
    · exact h _ c
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤a)
    have z := g i (by simp;omega)
    rw [List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range] at z
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact z.trans (mode_congr (by omega))
  intro i l
  have z := g (d+i) (by simp;omega)
  rw [List.getElem_append_right (by simp),Quad.Pulse.Beat.Toggle.trit,Ruler.add] at z
  simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left] at z
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add x t]
  exact z

theorem Edge.single (a : Edge x n p t u) (l : 2≤n) (s : Slot x n p .cell)
    (w : ∃cs, Field.Pair.Prime.parts u (march 9 223++v) cs 293 Plate.cell.start=true) :
    Edge x (n+293) (p+9) (t+223) v := by
  have := a.aligned
  have i := s.sync a.prior this
  exact rise (j:=9) (s.broadcast a.prior) (by omega) (by decide) (i.route l a.emit w)

theorem Edge.a (g : Edge x n p t (burst false)) (l : 2≤n) (s : Slot x n p .cell) :
    Edge x (n+293) (p+9) (t+223) short := g.single l s ⟨_,okAB⟩

theorem Edge.b (g : Edge x n p t (burst true)) (l : 2≤n) (s : Slot x n p .cell) :
    Edge x (n+293) (p+9) (t+223) (burst false) := g.single l s ⟨_,okBA⟩

theorem mergeFront : ∀i : Fin 293,
    Plate.twice.start.testBit i.val=Plate.cell.start.testBit i.val := by decide +kernel

theorem combine (s : Slot x n 0 .cell) (f : Slot x (n+293) 9 .cell) : Slot x n 0 .twice := by
  intro i l
  change i<586 at l
  change x (-↑(n+i:Nat))=Plate.twice.start.testBit i
  by_cases h : i<293
  · exact (s i h).trans (mergeFront ⟨i,h⟩).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 293≤i)
  rw [←Nat.add_assoc]
  exact (f k (by change k<293;omega)).trans (extend ⟨k,by omega⟩).symm

theorem Edge.two (g : Edge x n p t (burst false)) (l : 2≤n)
    (s : Slot x n p .cell) (f : Slot x (n+293) (p+9) .cell) :
    Edge x (n+586) (p+18) (t+446) (burst false) := by
  have := g.aligned
  have i := s.sync g.prior this
  have h : ∀r<t,trit x (n+293) r=mode (p+9+r) := s.broadcast g.prior
  have j : Slot (frame x t) (n+293) 9 .cell := by
    intro z hz
    rw [f.quiet h _ hz,Plate.word,Plate.word,show (p+9+t)%58=9%58 by omega]
  exact rise (j:=18) (f.broadcast h) (by omega) (by decide)
    ((combine i j).route l g.emit ⟨_,okAA⟩)

theorem Stock.first (s : Stock x n p) : Slot x n p .cell := by simpa using s 0

theorem Stock.drop (s : Stock x n p) (k : Nat) : Stock x (n+293*k) (p+9*k) := by
  intro j
  rw [show n+293*k+293*j=n+293*(k+j) by omega,
      show p+9*k+9*j=p+9*(k+j) by omega]
  exact s _

theorem repeatA (g : Edge x n p t (burst false)) (l : 2≤n) (s : Stock x n p) (k : Nat) :
    Edge x (n+586*k) (p+18*k) (t+446*k) (burst false) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have d := s.drop (2*k)
    rw [show n+293*(2*k)=n+586*k by omega,show p+9*(2*k)=p+18*k by omega] at d
    rw [show n+586*(k+1)=n+586*k+586 by omega,
        show p+18*(k+1)=p+18*k+18 by omega,show t+446*(k+1)=t+446*k+446 by omega]
    exact ih.two (by omega) d.first (d.drop 1).first

end Rule30.LampStop.Carrier29.Rim
