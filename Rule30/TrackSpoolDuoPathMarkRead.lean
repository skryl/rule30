import Rule30.TrackSpoolDuoPathMarkRaw

/-! Read fixed positions within each gate, before any external
branch-dependent mask lookup. On equal axes the requested output
is the literal bit at offset 56. On different axes the same test
works by recognizing 10 at offsets 2 and 75. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open Quad (Q code Live)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 200000

variable {α : Type} (a : Alphabet α) (r : Nat) (single : Bool)

def site (z : Int) (s i : Nat) := z-↑(304*r*(a.B/2))-↑i+↑s

def readGate (y : Row) (s : Nat) (z : Int) :=
  let atBit := fun i => y (site a r z s i)
  if single then atBit 56 else atBit 2 && !atBit 75

def readout (y : Row) (s : Nat) (z : Int) : Nat → List Bool
  | 0 => []
  | k+1 => readGate a r single y s z :: readout y s (Duo.next a r z) k

theorem nth (y : Row) (s : Nat) (z : Int) (k i : Nat) (e : i<k) :
    (readout a r single y s z k)[i]?=some (readGate a r single y s (Duo.finish a r z i)) := by
  induction k generalizing i z with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [readout,Duo.finish]
    | succ i =>
      rw [readout,List.getElem?_cons_succ,ih _ _ (by omega)]
      have b : Duo.finish a r (Duo.next a r z) i=Duo.finish a r z (i+1) := by
        rw [Duo.finish,Duo.next,Duo.finish,Nat.mul_succ];omega
      rw [b]

variable {a r single} {s : Nat} {y : Row} {z : Int} {u : Sym α → Action}
    {t : Sym α} {q : Q} {v : List (Sym α)}

theorem rawAt (h : Slice y s z q (unit a r u t)) (i : Nat) (e : i<76) :
    y (site a r z s i)=probe q (u t) i := by
  have k := Slice.jump h (fieldHold q r (a.place t) (List.range (a.B/2)))
  rw [fieldWidth,List.length_range] at k
  rw [probe,k i (by rwa [gateWidth])]
  rfl

theorem readOne (h : Slice y s z q (unit a r u t))
    (m : single=true → ∀b,(u t).hi b=((u t).lo && !b)) :
    readGate a r single y s z=value q (u t) := by
  dsimp only [readGate]
  split
  · rename_i e
    rw [rawAt h 56 (by decide)]
    exact one _ _ (m e)
  rw [rawAt h 2 (by decide),rawAt h 75 (by decide)]
  exact both _ _

theorem original {x : Row} (h : Live x s z q (strip a r u v)) :
    Slice (run x s) s z q (strip a r u v) := fun _ g => Quad.peek h g

theorem advanceStrip (d : Slice y s z q (strip a r u (t::v))) :
    Slice y s (Duo.next a r z) (advance (u t) q) (strip a r u v) := by
  have h := Slice.jump (v:=strip a r u v) d (act a r u q t)
  rw [unitWidth] at h
  exact h

end Rule30.TrackSpool.Duo.Twins.Path.Mark
