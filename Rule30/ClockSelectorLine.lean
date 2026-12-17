import Rule30.ClockSelectorToken

/-!
Splice any subsequent gate program behind the same comparison.
All command cells are ready on the same row for either outcome.
-/
namespace Rule30.ClockSelector
open Ruler (frame)
open Quad.Glider.Courier (Below)
open HiddenTile (Strip)

def Choice (x : Row) (j : Int) (p N : Nat) (b : Bool) :=
  (∀ t<N, Quiet (frame x t) j (odd (p+t))) ∧ Alert (frame x N) j b

def bridge (j : Int) : Row := fun i => (21 : Nat).testBit (i-(j-6)).toNat

def lower (y : Row) (j : Int) := prepare (bridge j) y (j-6) 1 7

def splice (x y : Row) (j : Int) (p N : Nat) := prepare x (lower y j) j p N

variable {x : Row} {j : Int} {p N : Nat} {b : Bool}

theorem Alert.stable {y : Row} (h : Alert x j b) (same : ∀ i≥j, y i=x i) :
    Alert y j b := by
  cases b with
  | true =>
    change Pulse x j at h
    change Pulse y j
    have sameWord {w : Nat} (f : Strip x j 16 w) : Strip y j 16 w :=
      fun i u => (same _ (by omega)).trans (f i u)
    exact h.imp sameWord sameWord
  | false =>
    change ∀ t<7, Quiet (frame x t) j (odd t) at h
    intro t ht
    rw [Quiet,Ruler.same same t j (by omega),Ruler.same same t (j+1) (by omega)]
    exact h t ht

theorem install (h : Choice x j p N b) (y : Row) :
    Strip (frame (splice x y j p N) (N+7)) (j-6) 4 (Forward.state b) ∧
      Below (frame (splice x y j p N) (N+7)) y (j-6) := by
  let z := frame (splice x y j p N) N
  have e : Below z (lower y j) j := ready h.1 _
  have six : Strip z (j-6) 6 21 := by
    intro i hi
    rw [e _ (by omega),lower,above (bridge j) y (j-6) 1 7 _ (by omega),bridge,
      show (j-6+↑i-(j-6)).toNat=i by omega]
  have f := token six (h.2.stable (Ruler.same (above x (lower y j) j p N) N))
  have atStart : prepare z y (j-6) 1 7 = z := by
    funext i
    by_cases r : i<j-6
    · rw [e i (by omega)]
      rw [prepare,Quad.Glider.Courier.paste,if_pos r,lower,prepare,
        Quad.Glider.Courier.paste,if_pos r]
    exact above _ _ _ _ _ _ (by omega)
  have g := ready f.1 y
  rw [atStart] at g
  rw [Ruler.add]
  exact ⟨f.2,g⟩

def continueWith (g : Forward.Program) (j : Int) : Row := fun i =>
  Forward.seed g false (i-(j-6))

theorem handoff (h : Choice x j p N b) (g : Forward.Program) :
    Forward.Ready (frame (splice x (continueWith g j) j p N) (N+7)) (j-6) b
      (Forward.compile g) := by
  obtain ⟨reg,tape⟩ := install h (continueWith g j)
  constructor
  · exact fun i hi => (reg i hi).symm
  intro k i hi
  have m := (Forward.initialized g false).tape k i hi
  change i < 456 at hi
  change _ = frame (splice x (continueWith g j) j p N) (N+7) (j-6-456*(↑k+1)+↑i)
  rw [tape _ (by omega),continueWith,
     show j-6-456*(↑k+1)+↑i-(j-6) = 0-456*(↑k+1)+↑i by omega]
  exact m

theorem forever (h : Choice x j p N b) (g : Forward.Program) (k : Nat) :
    frame (splice x (continueWith g j) j p N) (N+7+312*k) (j-6-456*↑k) =
      Forward.eval g b k := by
  rw [Ruler.add,frame, show j-6-456*↑k+↑(312*k:Nat)=j-6-144*↑k by omega]
  exact Forward.read (Forward.execution g (handoff h g) k)

end Rule30.ClockSelector
