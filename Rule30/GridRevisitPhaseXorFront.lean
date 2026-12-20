import Rule30.GridRevisitPhaseXorCheck

/-!
Checking the moving front and the undisturbed boundary separately.
The next X slot lies immediately west of that boundary.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Xor
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open HiddenTile.Cascade (change_bit)
open Bridge (Arrival)
open Packet (Has evolve)
open Ruler (frame)
open Fold (Live)

def Front (z : Row) (j : Int) (d x : Bool) := Strip z j width (patch (middle d) x)

variable {z : Row} {j : Int} {d x : Bool} {v : List Bool}

theorem Front.raw (h : Front z j d x) : z (j+834)=x ∧ z (j+835)=(!d) := by
  have e := entry d
  rw [before,Bool.and_eq_true,decide_eq_true_eq] at e
  have a := h 834 (by decide)
  have b := h 835 (by decide)
  rw [patch,change_bit,if_pos rfl] at a
  rw [patch,change_bit,if_neg (by decide),e.2.2] at b
  exact ⟨a,b⟩

theorem Front.depart (h : Front z j d x) :
    Arrival z j 1197 (target d x) (duration d x) := by
  have u : Has (view z j) 0 width (patch (middle d) x) := by
    intro i l
    rw [view,Int.zero_add]
    exact (h i l).symm
  have a := exit d x
  rw [after,Bool.and_eq_true] at a
  obtain ⟨g,w⟩ := (TagRelay.Sixteen.Ending.begin u).advance a.2
  rw [Tap.plane] at g
  refine ⟨fun i l => ⟨evolve (patch (middle d) x) i,?_,cleared a.1 l⟩,?_,?_⟩
  · intro k r
    have e := w i l k r
    rw [Tap.plane] at e
    exact e
  · intro i l
    have e := g i l
    rw [Int.zero_add] at e
    exact e.symm
  cases d <;> cases x <;> decide

theorem Front.live (h : Front z j d x) (r : Cold z j 1197 (true::v)) :
    Live (frame z 1123) (j-1194) (d ^^ x) v := by
  have a := h.depart
  have g := Fold.pick _ ((r.wait a.1).rephase a.2.2) a.2.1
  have t : duration d x+(Tap.start (target d x)+1)=1123 := by cases d <;> cases x <;> decide
  have b : Tap.value (target d x)=(d ^^ x) := by cases d <;> cases x <;> decide
  rwa [←Ruler.add,t,b] at g

theorem Front.cross (h : Front z j d x) (r : Cold z j 1197 (true::v)) :
    Arrival z (j-1194) 1210 (Tap.out (d ^^ x)) (1123+Tap.delay (d ^^ x)) := by
  have u : Cold z j 1197 [true] := by
    rw [Cold] at r ⊢
    exact ⟨r.1,trivial⟩
  have g := h.depart.go u
  have a : (target d x).next true=Tap.out (d ^^ x) := by cases d <;> cases x <;> decide
  have b : duration d x+((target d x).cost true+0)=1123+Tap.delay (d ^^ x) := by
    cases d <;> cases x <;> decide
  rw [finish,finish,elapsed,elapsed,a,b] at g
  exact g

private theorem late (h : (Tap.out d).On z j)
    (r : Strip z (j-↑(span true)) (span true) (body true (Tap.out d).phase)) :
    Front (frame z (age d)) (j-1194) d false ∧
    ∀ k<age d, Strip (frame z k) (j-359) 2 (tone (1123+Tap.delay d+k)) := by
  let m := j-↑(span true)
  let a := HiddenFollow.Phase.seed (Tap.out d) true
  let n := span true+(Tap.out d).width
  have u : Has (view z m) 0 (span true) (body true (Tap.out d).phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have g : Has (view z m) (0+↑(span true)) (Tap.out d).width (Tap.out d).code := by
    intro i l
    rw [view,show m+(0+↑(span true)+↑i)=j+↑i by unfold m;omega]
    exact (h i l).symm
  have w := entry d
  rw [before,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at w
  have b : Has (view z m) 0 n a := u.append g
  constructor
  · have e := ((TagRelay.Sixteen.Ending.begin b).advance w.1.1.1).1
    rw [Tap.plane] at e
    intro i l
    have p := e i l
    rw [view,Int.zero_add] at p
    rw [patch,change_bit]
    split
    · subst i;exact p.symm.trans w.2.1
    exact p.symm
  have t : Has (view z (j-359)) 0 (n-835) (a >>> 835) := by
    intro i l
    have e : 835≤n := by unfold n;rw [show span true=1194 by rfl];omega
    rw [Nat.testBit_shiftRight,b _ (by omega),view,view,
        show m+(0+↑(835+i:Nat))=j-359+(0+↑i) by unfold m;rw [show span true=1194 by rfl];omega]
  have p := ((TagRelay.Sixteen.Ending.begin t).advance w.1.1.2).2
  intro k l i hi
  have e := p k l i hi
  rw [Tap.plane] at e
  rw [←traced w.1.2 l,show 4=2^2 by rfl,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact e

private theorem sample (t : Nat)
    (r : Strip z (j-1194) (span true) (body true (1210+t))) : Strip z (j-359) 2 (tone t) := by
  have e := stock ⟨t%34,by omega⟩
  dsimp only [body,tone] at e
  rw [Nat.mod_mod,show (1210+t%34)%34=(1210+t)%34 by omega] at e
  have a : (body true (1210+t) >>> 835)%4=tone t := e
  intro i l
  rw [←a,show 4=2^2 by rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_shiftRight,show j-359+↑i=j-1194+↑(835+i:Nat) by omega]
  exact r _ (by rw [show span true=1194 by rfl];omega)

theorem Front.complete (h : Front z j d x) (r : Cold z j 1197 [true,true]) :
    Front (frame z 1776) (j-2388) (d ^^ x) false ∧
    ∀ k<1776, Strip (frame z k) (j-1553) 2 (tone k) := by
  have g := h.cross r
  rw [Cold] at r
  have s : Cold z (j-1194) 1210 [true] := r.2
  have w := (s.wait g.1).rephase g.2.2
  rw [Cold] at w
  obtain ⟨a,b⟩ := late g.2.1 w.1
  have t : 1123+Tap.delay (d ^^ x)+age (d ^^ x)=1776 := by cases (d ^^ x) <;> decide
  rw [←Ruler.add,t,show j-1194-1194=j-2388 by omega] at a
  refine ⟨a,fun k l => ?_⟩
  rw [show j-1553=j-1194-359 by omega]
  by_cases y : k<1123+Tap.delay (d ^^ x)
  · have v := s.wait (t:=k) (fun i p => g.1 i (by omega))
    rw [Cold] at v
    exact sample _ v.1
  have v := b (k-(1123+Tap.delay (d ^^ x))) (by omega)
  rwa [←Ruler.add,show 1123+Tap.delay (d ^^ x)+(k-(1123+Tap.delay (d ^^ x)))=k by omega] at v

end Rule30.Grid.Revisit.PhaseCounter.Xor
