import Rule30.HiddenTileOakTriple
import Rule30.CompassBellCrestTempoFieldCarryHeadsAlternate

/-! A prepared western half-line for a two-contact XNOR Queue job.
The physical answer reaches a guarded westbound transfer without
changing the prescribed lower continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
open Pulse (Word)
open Rule30.HiddenTile.Fir (view)
open Rule30.HiddenTile.Pine (Below put)
open Rule30.HiddenTile.Pine.Stream (putSame)
open Rule30.HiddenTile.Birch (sameUnder)
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit (paint)
open Routing.Op (LeftEq Pins)

def card (b : Bool) : Card := ⟨9,b⟩
def result (a b : Bool) := !(a^^b)
def mount (y : Row) := put (-1181) true (put (-1182) false (view y 1183))
def load (b : Bool) (y : Row) := prepare 0 (card b) (mount y)
def exitAt (x : Row) := view (run x 1670) (-1183)

variable {x y : Row} {i j z : Int} {k : Nat} {a b : Bool}

theorem output (a b : Bool) : (card b).output a=result a b := by
  cases a <;> cases b <;> decide

theorem changed (a b e f : Bool) :
    (card b).changed a e f=((result a b^^e)^^f) := by
  cases a <;> cases b <;> cases e <;> cases f <;> decide

theorem wireSame (n : Nat) (l : i<z+↑n)
    (h : ∀k,i+8*↑n≤k → k<z → x k=y k) : wire z x n i=wire z y n i := by
  induction n generalizing i with
  | zero => rw [wire,wire];exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [wire,wire,paint,paint]
    split
    · apply sameUnder _ _ _ _ (by omega)
      intro k g f
      exact ih (by omega) (fun m u v => h m (by omega) v)
    rfl

theorem pushSame (n : Nat) (l : i<j)
    (h : ∀k,i+↑n≤k → k<j-↑n → x k=y k) :
    push j b n x i=push j b n y i := by
  induction n generalizing x y with
  | zero => rw [push,push];exact h _ (by omega) (by omega)
  | succ n ih =>
    rw [push,push]
    apply ih
    intro k _ _
    exact putSame (fun m u v => h _ (by omega) (by omega))

theorem preserve (h : Pins x k y) : Pins (load b x) (2853+k) (load b y) := by
  intro i l u
  rw [load,load,prepare,prepare]
  apply pushSame _ u
  intro m a _
  rw [plug,plug]
  split
  · apply wireSame _ (by omega)
    intro n p q
    rw [mount,mount]
    apply putSame
    intro v r s
    apply putSame
    intro w e f
    exact h (1183+w) (by omega) (by omega)
  rfl

theorem guard (h : Below x (-1181) (mount y)) (e : x (-1181)=a) :
    let z := view (run x 2) (-1183)
    LeftEq z y ∧ z 0=(!a) ∧ z 1=true := by
  rw [mount] at h
  have p : Rule30.HiddenTile.Pine.Band x (-1181) (1,a.toNat) := by
    intro i hi
    change i<1 at hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,e]
    cases a <;> decide
  have b := h.restore.grow (h.grow p)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [view,run,run,run,h.restore.restore _ (by omega),view,
      show 1183+(-1183+i)=i by omega]
  · have u := h.restore.emit (h.emit e)
    change Rule30.step (Rule30.step x) (-1181-1-1)=(!a)
    rw [u]
    cases a <;> rfl
  have v := b 1 (by cases a <;> decide)
  exact v.trans (by cases a <;> decide)

theorem start (h : LeftEq x (load b y)) :
    State x 0 (x 0) (prepare 0 (card b) (mount y)) := ⟨rfl,h⟩

theorem lock (y : Row) : mount y (0-1182)=false := by
  rw [mount,put,if_neg (by decide)]
  decide

theorem transmitted (h : LeftEq x (load b y)) :
    LeftEq (exitAt x) y ∧ exitAt x 0=(!(result (x 0) b)) ∧ exitAt x 1=true := by
  obtain ⟨r,s⟩ := (start h).advance (lock y)
  rw [output] at r
  have g := guard s r
  rw [exitAt,show (1670:Nat)=1668+2 by rfl,run_add]
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur
