import Rule30.GridRevisitPhaseForkCounter

/-!
A common incoming phase and a common outgoing phase for the charge,
invert and hold stages. The absolute accumulated delay passes through.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Fetch (Idle Signal)

variable {x : Row} {j : Int} {p q t u : Nat} {b d : Bool}

theorem Fetch.Signal.prepend (a : Idle x j p t) (h : Signal (frame x t) j q u d)
    (l : (p+t)%34=q%34) : Signal x j p (t+u) d := by
  obtain ⟨z,s,e⟩ := h
  rw [←Ruler.add,←Nat.add_assoc] at s
  refine ⟨?_,s,by omega⟩
  intro i m
  by_cases v : i<t
  · exact a i v
  have f := z (i-t) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at f
  exact f.rephase (by omega)

theorem Fetch.Signal.phase (h : Signal x j p t d) :
    (p+13+(t+500))%34=531%34 := by
  have z : (lag d+18)%34=(out d).phase%34 := by cases d <;> decide
  have y' := h.2.2
  omega

theorem Xor.Cell.pass (h : Xor.Cell x j p b) (a : Signal x j p t d) :
    Signal x (j-5511) (p+85) (t+Xor.period d) (d ^^ b) := by
  obtain ⟨e,g⟩ := Fetch.sample a h.1
  obtain ⟨w,r⟩ := h.2.wait (t:=t+500) (fun i l => g.1 i (by omega))
  have u' := (w.rephase a.phase).send e
  have v := Fetch.Signal.prepend r u' (by have := a.phase;omega)
  rwa [show j-1194-4317=j-5511 by omega,show p+13+72=p+85 by omega,
    show t+500+(Xor.period d-500)=t+Xor.period d by unfold Xor.period;omega] at v

namespace Counter

def Cell (x : Row) (j : Int) (p : Nat) (b : Bool) :=
  Cold x j p [true] ∧ Tail x (j-1194) (p+13) b

theorem Cell.pass (h : Cell x j p b) (a : Signal x j p t d) :
    Signal x (j-5511) (p+85) (t+period b d) d := by
  obtain ⟨e,g⟩ := Fetch.sample a h.1
  obtain ⟨w,r⟩ := h.2.wait (t:=t+500) (fun i l => g.1 i (by omega))
  have u' := (w.rephase a.phase).send e
  have v := Fetch.Signal.prepend r u' (by have := a.phase;omega)
  rwa [show j-1194-4317=j-5511 by omega,show p+13+72=p+85 by omega,
    show t+500+(period b d-500)=t+period b d by unfold period;omega] at v

theorem pad_pass (h : Fetch.Stock x j p Xor.pad) (a : Signal x j p t d) :
    Signal x (j-738) (p+72) (t+540) d := by
  have v := Fork.travel Fork.verified a h
  rw [show width Xor.pad=738 by rfl,show j-↑(738:Nat)=j-738 by omega,
    show result Xor.pad (out d)=out d by cases d <;> decide,
    show duration Xor.pad (out d)=540 by cases d <;> decide,
    show t+lag d+540=t+540+lag d by omega] at v
  exact v

end Counter
end Rule30.Grid.Revisit.PhaseCounter.Fork
