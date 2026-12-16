import Rule30.DoubleTapePentRadixPairBoth

/-! Same quiet control, same turn and three distinct first alarms
from independent changes of two generated digits. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
open Seven (Seen)

def First (f : Nat → Row) (t : Nat) :=
  Seen f t ∧ detector.fires (f t) ∧ ∀s,s<t → ¬Seen f s ∧ ¬detector.fires (f s)

theorem Schedule.first {f : Nat → Row} {k j : Nat} {a b : Bool}
    (g : Schedule f k a b) (h : due a b j) (u : ∀r,due a b r → j≤r) :
    First f (anchor (4*k+1+j)) := by
  refine ⟨(g _).1.mpr ⟨j,rfl,h⟩,(g _).2.mpr ⟨j,rfl,h⟩,?_⟩
  intro t l
  rw [(g t).1,(g t).2]
  have e : ¬∃r,t=anchor (4*k+1+r) ∧ due a b r := by
    rintro ⟨r,w,q⟩
    have := u r q
    unfold anchor period at *
    omega
  exact ⟨e,e⟩

theorem Live.dates {x : Row} (g : Live x) (k : Nat) :
    First (editA x k false) (anchor (4*k+4)) ∧
    First (editB x k false) (anchor (4*k+2)) ∧
    First (edit x k false false) (anchor (4*k+1)) ∧
    First (operandA x k true) (anchor (4*k+4)) ∧
    First (operandB x k false) (anchor (4*k+2)) := by
  have a (r : Nat) (h : due false true r) : 3≤r := by simp [due] at h;omega
  have b (r : Nat) (h : due true false r) : 1≤r := by simp [due] at h;omega
  exact ⟨(g.firstWrite k false).first (by unfold due;decide) a,
    (g.secondWrite k false).first (by unfold due;decide) b,
    (g.schedule k false false).first (j:=0) (by unfold due;decide) (fun _ _ => Nat.zero_le _),
    (g.firstOperand k true).first (by unfold due;decide) a,
    (g.secondOperand k false).first (by unfold due;decide) b⟩

theorem experiment :
    ∃e : Encoding,
      let x := e.row (Queue.tape 6)
      Live x ∧ Date.quiet x ∧ ∀k,
        let z := orbit x (4*k)
        run z 65778 1742=true ∧ run z 68430 518=true ∧
        InputScan (run z period) data (4*k+1) false true true ∧
        (∀a b,Schedule (edit x k a b) k a b) ∧
        First (editA x k false) (anchor (4*k+4)) ∧
        First (editB x k false) (anchor (4*k+2)) ∧
        First (edit x k false false) (anchor (4*k+1)) := by
  have p : ∀k,0≤k → data (k+4)=data k := by
    intro k _
    rw [Nat.add_comm]
    exact same 1 k
  obtain ⟨e,h⟩ := installation (by decide : 0<4) p
  have g : Live (e.row (Queue.tape 6)) := h _
  refine ⟨e,g,g.quiet,?_⟩
  intro k
  obtain ⟨a,b,c⟩ := g.writes k
  obtain ⟨u,v,w,_⟩ := g.dates k
  exact ⟨a,b,c,g.schedule k,u,v,w⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
