import Rule30.CompassBellApertureSevenSoundPortRivetLedgerCounts

/-! Two consecutive physical reads of one datum. The earlier
complement has a pair of high neighbors. Changing it produces
exactly the one-cell change of the next row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def skew (x : Row) (p : Int) (d : Bool) :=
  x (p-2)=true ∧ x (p-1)=(!d) ∧ x p=true

theorem next {x : Row} {p : Int} {d : Bool} (h : skew x p d) :
    Rule30.step (Sentry.flip x (p-1))=Sentry.flip (Rule30.step x) p := by
  funext i
  by_cases a : i=p
  · subst i
    simp [Sentry.flip,Tower.trial,Rule30.step,localRule,show p≠p-1 by omega,
      show p+1≠p-1 by omega,h.2.2]
  conv => rhs;rw [Sentry.flip,Tower.trial,if_neg a]
  rw [Rule30.step,Rule30.step]
  have h1 := h.1
  have h2 := h.2.2
  by_cases b : i=p-1
  · subst i
    simp [Sentry.flip,Tower.trial,localRule,show p-1-1=p-2 by omega,h1,h2,
      show p-2≠p-1 by omega,show p≠p-1 by omega]
  by_cases c : i=p-2
  · subst i
    simp [Sentry.flip,Tower.trial,localRule,show p-2+1=p-1 by omega,h1,
      show p-2≠p-1 by omega,show p-2-1≠p-1 by omega]
  simp only [Sentry.flip,Tower.trial,if_neg b,if_neg (show i-1≠p-1 by omega),
    if_neg (show i+1≠p-1 by omega)]

theorem skewTable : ∀d : Bool,
    let s:=if d then Pace.table middle 38 else Pace.table long 74
    ∀i : Fin s.count,22<s.width i.val ∧
      (s.value i.val).testBit 20=true ∧ (s.value i.val).testBit 21=(!d) ∧
      (s.value i.val).testBit 22=true := by
  decide +kernel

variable {x : Row} {j : Int} {bs : List Piece} {d : Bool}

theorem prev (h : Hot x j (Pace.packet d++bs)) :
    skew (frame x 614) (j-704) d := by
  have a : (if d then Pace.table middle 38 else Pace.table long 74).On
      (frame x 614) (j-726) := by
    cases d
    · have z : Hot x j (fast++long::long::bs) := h
      have w := (z.travel.strip 74 (by decide)).2
      rw [←Ruler.add,show Pace.ticks fast+74=614 by decide,
        show Pace.width fast=624 by decide,
        show j-↑(624:Nat)-↑(span long)=j-726 by change j-↑(624:Nat)-↑(102:Nat)=_;omega] at w
      exact w
    have z : Hot x j (slow++middle::long::bs) := h
    have w := (z.travel.strip 38 (by decide)).2
    rw [←Ruler.add,show Pace.ticks slow+38=614 by decide,
        show Pace.width slow=648 by decide,
        show j-↑(648:Nat)-↑(span middle)=j-726 by change j-↑(648:Nat)-↑(78:Nat)=_;omega] at w
    exact w
  obtain ⟨i,hi,w⟩ := a
  obtain ⟨l,b,c,e⟩ := skewTable d ⟨i,hi⟩
  dsimp only at l b c e
  rw [skew,show j-704-2=j-726+↑(20:Nat) by omega,
    show j-704-1=j-726+↑(21:Nat) by omega,
    show j-704=j-726+↑(22:Nat) by omega,w _ (by omega),w _ (by omega),w _ (by omega)]
  exact ⟨b,c,e⟩

theorem earlier (n k : Nat) (u v : Data) (d : Bool) :
    let w:=u++d::v
    let x:=seed n k w
    let p:=site (launch n w.length k) u
    let y:=run x (time u-1)
    skew y p d ∧ Rule30.step (Sentry.flip y (p-1))=Sentry.flip (run x (time u)) p := by
  dsimp only
  have a := prev (visit (u:=u) (v:=v) (d:=d) (installed n k (u++d::v)))
  rw [←Ruler.add,Pace.length,Pace.duration,
    show 68+(714*u.length+17*u.count true)+614=time u-1 by unfold time;omega] at a
  let j:=launch n (u++d::v).length k
  have g : skew (run (seed n k (u++d::v)) (time u-1)) (site j u) d := by
    unfold skew at a ⊢
    change skew (frame _ _) (j-↑(828*u.length:Nat)-704) d at a
    unfold skew frame at a
    rw [show j-↑(828*u.length:Nat)-704-2+↑(time u-1:Nat)=site j u-2 by unfold site time;omega,
      show j-↑(828*u.length:Nat)-704-1+↑(time u-1:Nat)=site j u-1 by unfold site time;omega,
      show j-↑(828*u.length:Nat)-704+↑(time u-1:Nat)=site j u by unfold site time;omega] at a
    exact a
  refine ⟨g,?_⟩
  rw [next g,←run,show (time u-1).succ=time u by unfold time;omega]

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
