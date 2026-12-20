import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateMark

/-!
The equality bit is on the path to the physical marker. Suppress just
that bit at a zero. Subsequent markers disappear forever. Meanwhile
the lower register keeps subtracting and all further eastern signals
are unchanged.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
open HiddenTile (Strip)
open Ruler (frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 3300

def branch (x : Row) (j : Int) (w : Word) : Row := fun i =>
  if i<j then w.dark.testBit (i-(j-22)).toNat else x i

variable {x : Row} {j : Int} {w : Word}

theorem branch_ready (g : Supply x j) (w : Word) :
    Placed (branch x j w) j (.block w) ∧ Supply (branch x j w) j := by
  constructor
  · intro i l
    rw [branch,if_pos (by omega),show (j-22+↑i-(j-22)).toNat=i by omega]
    rfl
  apply g.congr
  intro i l
  rw [branch,if_neg (by omega)]

theorem At.enter (h : At x j w) (g : Supply x j) (e : w.low.value=0) :
    ∀i,j-22≤i → suppress x j i=frame (branch x j w) 148 i := by
  intro i l
  by_cases d : j≤i
  · rw [suppress,HiddenTile.Relay.put,if_neg (by omega)]
    apply Ruler.same (a:=j) _ _ _ d
    intro u v
    rw [branch,if_neg (by omega)]
  have y := h.force (g 272)
  obtain ⟨b,a⟩ := branch_ready g w
  have z := b.phase a 148
  rw [←w.silent e] at z
  have v := (y (i-(j-22)).toNat (by omega)).trans (z _ (by omega)).symm
  rwa [show j-22+↑(i-(j-22)).toNat=i by omega] at v

theorem At.stop (h : At x j w) (g : Supply x j) (e : w.low.value=0) (t : Nat) :
    ¬Mark (frame (suppress x j) t) j := by
  obtain ⟨b,a⟩ := branch_ready g w
  apply mt _ (b.blocked a (148+t))
  intro v i l
  rw [Ruler.add,←Ruler.same (h.enter g e) t _ (by omega)]
  exact v i l

theorem At.keep (h : At x j w) (g : Supply x j) (m : Nat) :
    Strip (frame (suppress x j) (124+272*m)) (j-18) 18 (w.roll (m+1)).low.seed := by
  have a := (h.loop (g (272*(m+1))) (Nat.le_refl _)).low
  intro i l
  rw [intact _ _ _ _ (by omega),show 148+(124+272*m)=272*(m+1) by omega]
  exact a i l

theorem At.decisive (h : At x j w) (g : Supply x j) (m : Nat) (e : (w.roll m).value=0) :
    let y := frame x (272*m)
    frame y 148 (j-21)=true ∧ Mark (frame y 151) j ∧
    frame y 272 (j-22)=true ∧ frame (suppress y j) 124 (j-22)=false ∧
    (∀t,¬Mark (frame (suppress y j) t) j) ∧
    ∀n,Strip (frame (suppress y j) (124+272*n)) (j-18) 18 ((w.roll m).roll (n+1)).low.seed := by
  have p := h.loop (g (272*m)) (Nat.le_refl _)
  have a := g.tail m
  have z : (w.roll m).low.value=0 := by unfold Word.value at e;omega
  have b : (w.roll m).high=false := by
    unfold Word.value at e
    cases f : (w.roll m).high <;> simp [f] at * <;> omega
  have u : (w.roll m).zero=true := decide_eq_true z
  refine ⟨(p.read (a 272)).2.1.trans u,(p.when a 151).2 (by omega),?_,
    (p.hold (a 272)).trans b,p.stop a z,p.keep a⟩
  exact (p.read (a 272)).2.2.high.trans (by rw [Word.next];dsimp only;rw [u,b];rfl)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate
