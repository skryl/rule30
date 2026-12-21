import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanNegative

/-! The first occurrence of either local word is the
answer. Both outcomes use the same fixed cells. The enabled or
disabled charge then runs on the same orbit, with a fresh lag
and the full remaining stock. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

namespace Negative
open Rearm (West)

variable {x y : Row} {n m k t r s j : Nat} {b : Bool} {v : Cells}

theorem avoid (e : Trail x y n t) (u : ¬present (frame y r) m)
    (f : n+2*(r-t)≤m) : ¬present (frame x r) m := by
  intro a
  apply u
  intro i l
  change West (frame y r) m i=_
  rw [←e.spread f]
  exact a i l

theorem inspect (b : Bool) : ∀r : Fin 43,
    ¬∀i : Fin 13,(internal b r.val).testBit (18+r.val+i.val)=symbol.testBit i.val := by
  cases b <;> decide +kernel

theorem last (g : Race x y n k b) (l : r<43) :
    ¬present (frame x (29*k+976+r)) (n+1448+r) := by
  have f := g.cell.opening g.space g.old
  have q := f.gate.wait (Strip.cycle (Pilot.quiet b).1) f.entry (Nat.le_refl k)
  have a : Shows (frame (frame x 976) (29*k)) (n+1430) ((stage 2).take r) := by
    intro i h
    rw [List.getElem_take]
    exact f.data i (by rw [List.length_take] at h;omega)
  have v := q.apply a
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,Nat.add_comm 976 (29*k),List.length_take,
    Nat.min_eq_left (by rw [show (stage 2).length=56 by decide];omega : r≤(stage 2).length)] at v
  intro y
  apply inspect b ⟨r,l⟩
  intro i
  have u : frame x (29*k+976+r) (-↑(n+1430+(18+r+i.val):Nat))=
      (internal b r).testBit (18+r+i.val) := v _ (by omega)
  rw [show n+1430+(18+r+i.val)=n+1448+r+i.val by omega] at u
  exact u.symm.trans (y _ i.isLt)

theorem before (g : Race x y n k b) (e : ¬present (frame y s) (n+r))
    (l : r<1491) (f : s+472=29*k+r) :
    ¬present (frame x s) (n+r) := by
  by_cases u : r≤944
  · exact avoid g.inlet e (by omega)
  by_cases v : r≤1205
  · exact avoid g.pad e (by omega)
  by_cases a : r≤1368
  · exact avoid (g.inside Checkpoint.one) e (by omega)
  by_cases c : r≤1422
  · exact avoid (g.inside Checkpoint.two) e (by omega)
  by_cases d : r≤1455
  · exact avoid (g.inside Checkpoint.three) e (by omega)
  have h := last g (r:=r-1448) (by omega)
  rw [show 29*k+976+(r-1448)=s by omega,show n+1448+(r-1448)=n+r by omega] at h
  exact h

theorem earlier (g : Race x y n k b) (e : ¬present (frame y s) (n+r))
    (l : r<3741) (f : s+1545≤29*k+r) :
    ¬present (frame x s) (n+r) := by
  by_cases h : r≤3090
  · exact avoid g.inlet e (by omega)
  exact avoid g.exit e (by omega)

theorem premature (g : Fresh x 2 v) (h : Fresh y 2 v) (q : Quiet y 2 23)
    (a : Arrival x 2 23 (6+29*address v j)) (e : t<date j) :
    ¬reply (run x t) := by
  have b : Before x 2 23 6 := fun i l => a.prior i (by omega)
  have u := startTogether (g.equal h) (by decide) b q
  rw [located]
  by_cases c : t≤6
  · exact avoid u (absent h q _ t (by omega)) (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤t)
  let i := (s+472)/3741
  let r := (s+472)%3741
  let n := 2+3741*i
  have d : 6+s+468=n+r := by unfold n i r;omega
  have old : Arrival (frame x 6) 2 0 (29*address v j) := Rearm.ready a
  have cold : Quiet (frame y 6) 2 0 := by
    intro m
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (q _).trans (clock_congr (by omega))
  have w := g.boot b
  have f := h.boot (fun m _ => q m)
  have a' : Race (frame x 6) (frame y 6) n (address v j+lag v i) (v i) :=
    ⟨by unfold n;omega,farther (u 6 (by decide)) (by unfold n;omega),w i,
      w.move (by decide) old i,f.silent cold i⟩
  have y' := absent h q (n+r) (6+s) (by unfold n;omega)
  rw [Ruler.add] at y'
  rw [Ruler.add,d]
  have p : r<3741 := by unfold r;omega
  have z := balance v i
  unfold date at e
  by_cases l : i=j
  · have m : address v i=address v j := by rw [l]
    exact before a' y' (by unfold n at d;omega) (by unfold n at d;omega)
  have z' := space v (show i<j by unfold n at d;omega)
  exact earlier a' y' p (by unfold n at d;omega)


theorem receive (g : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) :
    reply (run x (date j)) ↔ v j=false := by
  constructor
  · intro h
    exact (g.select a).1.symm.trans (raw h)
  intro e
  have z := g.live (by decide) a j
  rw [e] at z
  have f := hit z
  rw [←Ruler.add,balance,show 6+(1019+29*(129*j))=date j by unfold date;omega,
      show 2+3741*j+1491=date j+468 by unfold date;omega] at f
  exact (located _ _).mpr f

end Negative

def answer (x : Row) := fires x ∨ Negative.reply x

structure Response (x : Row) (t : Nat) (b : Bool) : Prop where
  yes : fires (run x t) ↔ b=true
  no : Negative.reply (run x t) ↔ b=false
  data : run x t (-469)=b
  prior : ∀u<t,¬answer (run x u)

variable {x y : Row} {v : Cells} {j t u : Nat} {b c : Bool}

theorem Response.here (h : Response x t b) : answer (run x t) := by
  cases b
  · exact Or.inr (h.no.mpr rfl)
  exact Or.inl (h.yes.mpr rfl)

theorem Response.unique (h : Response x t b) (g : Response x u c) : t=u ∧ b=c := by
  by_cases f : t=u
  · subst u
    exact ⟨rfl,h.data.symm.trans g.data⟩
  by_cases l : t<u
  · exact (g.prior t l h.here).elim
  exact (h.prior u (by omega) g.here).elim

theorem Fresh.quiet (s : Fresh x 2 v) (q : Quiet x 2 23) (t : Nat) :
    ¬answer (run x t) := by
  rintro (h|h)
  · exact s.noAlarm q t h
  exact Negative.absent s q _ t (by omega : 2≤t+468) ((Negative.located _ _).mp h)

theorem Fresh.response (g : Fresh x 2 v) (h : Fresh y 2 v) (q : Quiet y 2 23)
    (a : Arrival x 2 23 (6+29*address v j)) :
    Response x (date j) (v j) :=
  ⟨(g.select a).2,Negative.receive g a,(g.select a).1,
    fun _ l u => u.elim (g.before h q a l) (Negative.premature g h q a l)⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
