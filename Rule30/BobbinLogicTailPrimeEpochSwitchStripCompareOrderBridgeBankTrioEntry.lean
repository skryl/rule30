import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioLink

/-! The comparison-controlled update on ray 118 can be the
first write in the series. It may either hold or toggle. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

variable {x : Row} {t : Nat} {w : Nat → Bool} {q : Bool}

theorem unique {u i j p : Nat} (a : Active x u i p) (b : Active x u j p) : i=j := by
  have ne (c : Bool) : (!c)≠c := by cases c <;> decide
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (ne _ (a.flip.symm.trans (b.lower _ (by omega))))
  · exact l
  exact False.elim (ne _ (b.flip.symm.trans (a.lower _ (by omega))))

theorem barrier {n u : Nat} (h : installed x t n w q)
    (e : Shield.gate n=tap (n+1)) (l : Shield.delay n≤u) :
    Active x (t+u) (Shield.gate n) (Shield.period n) := by
  have first := Shield.reached (Shield.start h) l
  have last := Shield.reached (Shield.start h) (u:=u+Shield.period n) (by omega)
  have a := Shield.again (n:=n) (t:=Shield.align t n w q+u) (by unfold Shield.delay at l;omega)
  refine ⟨?_,?_,?_⟩
  · rw [show (↑(Shield.gate n):Int)-1=↑(Shield.stop n) by unfold Shield.gate;omega]
    exact Shield.locked h l
  · intro i b
    have c : i≤↑(Shield.stop n) := by unfold Shield.gate at b;omega
    rw [Nat.add_assoc,last _ c,←Nat.add_assoc,a _ (by rw [←e];exact b),first _ c]
  rw [Nat.add_assoc]
  exact Shield.alternating h e l

theorem second (h : installed x t 0 w q) (u : Nat) (l : t+1632≤u) :
    Active x u 118 (span 1) := by
  have g := barrier h (Shield.firstGate.trans Shield.secondRank.symm) (u:=u-t)
    (by rw [Shield.firstDelay];omega)
  rw [Nat.add_sub_of_le (by omega),Shield.firstGate] at g
  exact g

theorem positions (h : installed x t 0 w q) :
    dest x t 0=30 ∧ dest x t 1=118 := by
  let v := max (fromTime x t 1) (t+1632)
  exact ⟨(known h).trans Shield.firstRank,
    unique (active h 1 v (Nat.le_max_left _ _)) (second h v (Nat.le_max_right _ _))⟩

def start (x : Row) (t : Nat) (w : Nat → Bool) (r : Nat) :=
  Relay.contact t w r+1+(dest x t 2-118)

theorem entry (h : installed x t 0 w q) (r : Nat) :
    let u := Relay.contact t w r
    let v := launch x t (start x t w r) 0
    ∃d : Nat,(d=8 ∨ d=24) ∧ Link x 118 (dest x t 2) u v d (q ^^ Shield.decision t 0 w) := by
  let s := start x t w r
  have b := (selected h 0 s).1
  have a := launched h s 0
  have c := readyAt h 0
  rw [(positions h).2] at c
  have z := Shield.firstPair h (r+1)
  have g : t+1632+8*(r+1)≤Relay.contact t w r := z.1
  have f (u : Nat) (l : Relay.contact t w r≤u) : Active x u 118 (span 0+span 0) := by
    exact second h u (by omega)
  exact connect f c a.ready b z.2.2.2.1 a.chosen

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
