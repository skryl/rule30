import Rule30.CompassBellPortFormat

/-!
The independent code has blank left exterior and the original fixed
143-bit right exterior. At all times the last disagreement with the
translated row is at ray 6. The phase distinction therefore survives
arbitrary translations of whole rows as well.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

variable (d : Word) (t : Nat)

theorem front : Beam.Front (frame (master d) t) 6 := by
  have f : Beam.Front (master d) 6 := by
    refine ⟨?_,?_⟩
    · rw [Beam.copy,upper _ _ (by decide),upper _ _ (by decide)]
      decide
    intro i hi
    rw [Beam.copy,upper _ _ (by omega),upper _ _ (by omega)]
    by_cases j : i<9
    · have r : i=7 ∨ i=8 := by omega
      rcases r with rfl|rfl <;> decide
    simp only [Bridge.seed,if_neg (by omega : ¬i<0),if_neg j,if_neg (by omega : ¬i+143<0),
      if_neg (by omega : ¬i+143<9),HeadPilot.tail]
    rw [show (i+143+110*96-7)%143=(i+110*96-7)%143 by omega]
  have u := Beam.moves f t
  constructor
  · rw [Beam.copy,frame,frame,show (6:Int)+143+↑t=6+↑t+143 by omega]
    exact u.1
  intro i hi
  rw [Beam.copy,frame,frame,show i+143+↑t=i+↑t+143 by omega]
  exact u.2 _ (by omega)

theorem separated (p q : Target) (u v : Word) (s : Nat) (g : Int)
    (eq : ∀ i, frame (master (tag p u)) t i=frame (master (tag q v)) s (i+g)) :
    g=0 ∧ p=q ∧ u=v := by
  have a := front (tag p u) t
  have b := front (tag q v) s
  have e : g=0 := by
    rcases Int.lt_trichotomy g 0 with neg|zero|pos
    · have f := a.2 (6-g) (by omega)
      rw [Beam.copy,eq,eq,show 6-g+g=6 by omega,show 6-g+143+g=6+143 by omega] at f
      exact False.elim (b.1 f)
    · exact zero
    have f := b.2 (6+g) (by omega)
    rw [Beam.copy,show 6+g+143=6+143+g by omega,←eq,←eq] at f
    exact False.elim (a.1 f)
  rw [e] at eq
  exact ⟨e,distinct p q u v t s (funext fun i => by simpa using eq i)⟩

def radius := margin d+2*t
def endAt : Int := 150+33*↑(96+t:Nat)%143
def patch := List.ofFn fun i : Fin (endAt t+↑(radius d t)).toNat =>
    frame (master d) t (↑i.val-↑(radius d t))

theorem beyond (n : Nat) :
    frame (master d) t (endAt t+↑n)=HeadPilot.background.read n := by
  rw [screenAt _ _ _ (by unfold endAt; omega),Bridge.upper _ _ (by unfold endAt; omega),
    HeadPilot.rotate _ _ (by unfold endAt; omega),HeadPilot.periodBit,HeadPilot.tail,
    show ((endAt t+↑n+110*↑(96+t:Nat)-7)%143).toNat=n%143 by unfold endAt;omega]
  rfl

theorem support : Span.covers (frame (master d) t) (radius d t) := by
  intro i hi
  rw [frame]
  apply ((edge d).after t).2
  unfold radius at hi
  omega

def encode (p : Target) : Encoding where
  left := Watched.code.right
  right := HeadPilot.background
  start w := -↑(radius (tag p w) (Signal.date p 0 w))
  data w := patch (tag p w) (Signal.date p 0 w)

theorem encoded (p : Target) (w : Word) :
    (encode p).row w=frame (master (tag p w)) (Signal.date p 0 w) := by
  let d := tag p w
  let t := Signal.date p 0 w
  funext i
  rw [Encoding.row]
  change (if i< -↑(radius d t) then Watched.code.right.read (-↑(radius d t)-i-1).toNat else
    let k := (i- -↑(radius d t)).toNat
    if h : k<(patch d t).length then (patch d t).get ⟨k,h⟩
    else HeadPilot.background.read (k-(patch d t).length))=frame (master d) t i
  split
  · rename_i a
    rw [support _ _ _ a]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (↑(i- -↑(radius d t)).toNat:Int)-↑(radius d t)=i by omega]
  rename_i a
  have e : 0<endAt t := by unfold endAt;omega
  simp only [patch,List.length_ofFn] at a ⊢
  rw [←beyond d t,show endAt t+↑((i- -↑(radius d t)).toNat-
    (endAt t+↑(radius d t)).toNat:Nat)=i by omega]

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
