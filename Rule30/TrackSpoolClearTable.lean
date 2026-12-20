import Rule30.TrackSpoolClear

/-!
Five ticks before a prefix return the unmodified stock between
two data cells has one of three phases. These distinguish zero, odd
and positive even numbers of cold lanes seen so far.
-/
namespace Rule30.TrackSpool.Clear
open HiddenTile.Ivy.Fifo (Word)
open Cross (raw view border cross input fill Column)
open RingScan.Carry
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

inductive Mode where
  | fresh | odd | even
  deriving DecidableEq, Repr
namespace Mode

def cells : Mode → Column
  | fresh => [hot,hot,warm,hot,cold]
  | odd => [cold,hot,warm,hot,hot]
  | even => [hot,hot,warm,cold,hot]
def band : Mode → Word
  | fresh => [true,true,true,false,false]
  | odd => [true,false,false,false,true]
  | even => [true,false,true,true,true]
def move (q : Mode) (b : Bool) : Mode :=
  if b then q else match q with
  | fresh => odd
  | odd => even
  | even => odd
def label (n : Nat) := if n=0 then fresh else if n%2=1 then odd else even

theorem step (n : Nat) (b : Bool) :
    (label n).move b=label (n+if b then 0 else 1) := by
  cases b
  · by_cases a : n=0
    · subst n; rfl
    by_cases v : n%2=1
    · simp [label,move,a,v,show ¬(n+1)%2=1 by omega]
    simp [label,move,a,v,show (n+1)%2=1 by omega]
  rfl

theorem wait (q : Mode) : cross q.cells (input true)=(q.cells,q.band) := by
  cases q <;> decide +kernel

theorem hold (q : Mode) (n : Nat) :
    cross q.cells (fill (input true) n)=(q.cells,fill q.band n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill,Cross.join,wait];dsimp only;rw [ih];rfl
end Mode

def patch (b : Bool) := input b ++ fill (input true) 3
def field (m : Nat) (b : Bool) := patch b ++ fill (input true) (4*(m-1))
def spent (q : Mode) (b : Bool) := (cross q.cells (patch b)).2

theorem settle (q : Mode) (b : Bool) : (cross q.cells (patch b)).1=(q.move b).cells := by
  cases q <;> cases b <;> decide +kernel

theorem transfer (q : Mode) (b : Bool) (m : Nat) :
    cross q.cells (field m b)=
      ((q.move b).cells,spent q b ++ fill (q.move b).band (4*(m-1))) := by
  rw [field,Cross.join,settle,Mode.hold];rfl

theorem width (q : Mode) (b : Bool) : (spent q b).length=20 := by
  rw [spent,Cross.width];rfl

theorem size (m : Nat) (b : Bool) (l : 0<m) : (field m b).length=20*m := by
  rw [field,List.length_append,Cross.size,show (patch b).length=20 from rfl,
    show (input true).length=5 from rfl];omega

theorem fillBit (m i : Nat) (l : i<5*m) :
    (fill (input true) m)[i]?=some (decide (i%5<3)) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [fill]
    by_cases p : i<5
    · rw [List.getElem?_append_left (by exact p)]
      have g : ∀j:Fin 5,(input true)[j.val]?=some (decide (j.val%5<3)) := by decide +kernel
      exact g ⟨i,p⟩
    rw [List.getElem?_append_right (by exact Nat.le_of_not_lt p),
      show (input true).length=5 from rfl,ih _ (by omega)]
    exact congrArg some (decide_eq_decide.mpr (by omega))

theorem data (m i : Nat) (b : Bool) (l : i<20*m) :
    (field m b)[i]?=some (if i=2 then b else decide (i%5<3)) := by
  rw [field]
  by_cases a : i<20
  · rw [List.getElem?_append_left (by exact a)]
    have h : ∀j:Fin 20,(patch b)[j.val]?=some (if j.val=2 then b else decide (j.val%5<3)) := by
      cases b <;> decide +kernel
    exact h ⟨i,a⟩
  rw [List.getElem?_append_right (by exact Nat.le_of_not_lt a),show (patch b).length=20 from rfl,
    fillBit _ _ (by omega),if_neg (by omega)]
  exact congrArg some (decide_eq_decide.mpr (by omega))

end Rule30.TrackSpool.Clear
