import Rule30.HiddenTileDifferenceEarly

/-!
For ties or higher counts the two rays needed by the lower stripe
follow the ordinary period-17 clock up to the comparison instant.
Then a tie gives a seam and a higher count gives an untouched triple.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece
open Balance (launch blanks)

variable {x : Row} {j : Int} {p t k : Nat} {bs : List Piece} {w : List Bool}

theorem bottom (h : Cold x j p bs) (g : Strip x j 2 (clock false p%4)) :
    Strip x (j-↑(width bs)) 2 (clock false (p+offset bs)%4) := by
  induction bs generalizing j p with
  | nil => simpa only [width,offset,Nat.add_zero,Int.natCast_zero,Int.sub_zero] using g
  | cons b bs ih =>
    rw [Cold] at h
    rw [width,offset,←Nat.add_assoc,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih h.2 (piecePair h.1)

theorem active (h : Hot x j bs) (ht : t<ticks bs) :
    Strip (frame x t) (j-↑(width bs)) 2 (clock false (t+offset bs)%4) := by
  induction bs generalizing x j t with
  | nil => rw [ticks] at ht;omega
  | cons b bs ih =>
    by_cases early : t<cost b
    · obtain ⟨c,i,hi,f⟩ := h.strip t (by omega)
      have z := List.all_eq_true.mp (Pace.checked b t early) i (List.mem_range.mpr hi)
      rw [Book.test,Bool.and_eq_true,decide_eq_true_eq] at z
      rw [width,offset,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega,
        show t+(phase b+offset bs)=phase b+t+offset bs by omega]
      exact bottom c (f.trim z.1.1 z.1.2)
    rw [ticks] at ht
    have g := ih h.next (t:=t-cost b) (by omega)
    rw [←Ruler.add,show cost b+(t-cost b)=t by omega,
      show j-↑(span b)-↑(width bs)=j-↑(span b+width bs) by omega] at g
    have z := reset b
    rw [width,offset,clock,show (t+(phase b+offset bs))%17=(t-cost b+offset bs)%17 by omega]
    exact g

theorem shield (e : Calibrated x k w) (h : k≤w.count true) (ht : t<stop k w.length) :
    Strip (frame x t) (gate k w.length) 2 (clock false t%4) := by
  rw [←place]
  have s := size k w
  rw [Calibrated] at e
  by_cases early : t<68
  · obtain ⟨c,g⟩ := e.approach t (by omega)
    obtain ⟨a,b⟩ := guard false ⟨t,by change t<68;omega⟩
    have z := bottom c (g.trim a b)
    rw [clock,show t%17=(t+offset (pathTo k w))%17 by omega]
    exact z
  have z := active e.wake (t:=t-68) (by unfold stop at ht;omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega,clock,
    show (t-68+offset (pathTo k w))%17=t%17 by omega] at z
  exact z

theorem exactTime (e : Calibrated x k w) (h : w.count true=k) :
    seam.On (frame x (stop k w.length)) (gate k w.length) := by
  have f : Installed x (launch k w.length) (pathTo k w++[]) := by
    rw [List.append_nil];exact e
  have g := f.travel.2
  have s := size k w
  rw [place,show 68+ticks (pathTo k w)=stop k w.length by unfold stop;omega] at g
  exact g

theorem overshoot (e : Calibrated x k w) (h : k<w.count true) :
    Strip (frame x (stop k w.length)) (gate k w.length) 78 (body middle 0) := by
  let r := lead k w++blanks 9
  have f : Installed x (launch k w.length) (r++[middle]) := by
    unfold r;rw [List.append_assoc];exact e
  have s := leadSize k w
  have u : ticks r=ticks (lead k w)+612 ∧ width r=width (lead k w)+702 ∧
      offset r=offset (lead k w) := by
    unfold r
    rw [ticks_append,width_append,offset_append,(Balance.plain 9).1,
      (Balance.plain 9).2.1,(Balance.plain 9).2.2]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨j,p,b,c,g,_,d⟩ := f.slice (stop k w.length) (by unfold stop;omega)
  have z := c.endOf.phase_eq (q:=0) (by unfold stop at *;omega)
  rw [g,Cold,show launch k w.length-↑(width r)-↑(span middle)=gate k w.length by
    change launch k w.length-↑(width r)-78=gate k w.length
    unfold gate stop launch Balance.port Balance.time;omega] at z
  exact z.1

end Rule30.HiddenTile.Difference
