import Rule30.ForwardLoomFeedResult
import Rule30.ForwardLoomPairSignal

/-! A generated Relay bit supplies the first literal for the
four-slot pair program. The other literals and length determine
every command, with no copy of that bit in the control strip. -/
namespace Rule30.ForwardLoom.Feed.Pair
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Command Tape build applyTo)
open PairRead (Word Phase phase start pass read revisit marked)

def prepare (p : Phase) : Command := fun s =>
  read 0 (decide (s=.first)) (start p)

def plan (w : Word) :=
  prepare (phase 0 w) :: (pass read 1 w.tail ++ pass (revisit (phase 0 w)) 1 w.tail)

def ops (w : Word) := build (plan w)
def head (w : Word) := w.headD false

theorem literal (a b : Bool) (w : Word) : ops (a::w)=ops (b::w) := rfl

theorem size (b : Bool) (w : Word) : (ops (b::w)).length=4*(2*w.length+1) := by
  rw [ops,Switch.length,plan,List.length_cons,List.length_append,PairRead.length,PairRead.length,
    List.tail_cons]
  omega

theorem source (w : Word) :
    marked w ↔ (ops w).foldl Switch.act (state (head w))=.first := by
  rw [PairRead.classification,ops,Switch.effect]
  cases w with
  | nil => rfl
  | cons b w =>
    have id (p : Phase) (s : State) : revisit p 0 b s=s := by simp [revisit]
    rw [PairRead.commands,PairRead.pass,PairRead.pass,List.cons_append,List.foldl_cons,List.foldl_append,
      List.foldl_cons,applyTo,id,plan,List.foldl_cons,List.foldl_append]
    cases b <;> rfl

def launcher (m : Nat) (w : Word) := Relay.tape m (head w)

def encoding (m : Nat) : Encoding where
  left := Relay.code.left
  right := Relay.code.right
  start w := (Feed.code (ops w)).start (launcher m w)
  data w := (Feed.code (ops w)).data (launcher m w)

theorem placed (m : Nat) (w : Word) :
    (encoding m).row w=Feed.row (ops w) m (head w) := rfl

theorem separate (a b : Bool) (m : Nat) (w : Word) (i : Int)
    (e : i<9+143*↑(shifts (ops (a::w)).length (delay m))) :
    (encoding m).row (a::w) i=(encoding m).row (b::w) i := by
  rw [placed,placed,Feed.row,Feed.row,Feed.placed,Feed.placed,literal a b]
  rw [literal a b] at e
  rw [lower _ (by dsimp [delay,Toggle.due];omega) (relay _ _) i e,
    lower _ (by dsimp [delay,Toggle.due];omega) (relay _ _) i e]

theorem exact (m : Nat) (w : Word) :
    Prefix.alarm.eventually ((encoding m).row w) ↔ marked w := by
  rw [placed,ordinary,source]

theorem timing (m : Nat) (w : Word) :
    (marked w → first ((encoding m).row w) (deadline (ops w).length (delay m) (delay m)+16)) ∧
    (¬marked w → ¬rings ((encoding m).row w)) := by
  rw [placed,source]
  exact Feed.timing _ _ _

theorem redirect (m : Nat) (w : Word) :
    let y := run ((encoding m).row (true::w)) (promotion m)
    let i := coord (ops (true::w)) m (tap m)
    Prefix.alarm.eventually (Copy.flip y i) ↔ marked (false::w) := by
  dsimp only
  rw [placed,←exact m (false::w),placed]
  exact Feed.diagnostic (ops (true::w)) m

def block (a : Bool) (u v : Word) :=
  prepare (phase 0 (a::(u++v))) :: pass read 1 u

def tail (a : Bool) (u v : Word) :=
  pass read (phase 1 u) v ++ pass (revisit (phase 0 (a::(u++v)))) 1 (u++v)

theorem split (a : Bool) (u v : Word) :
    ops (a::(u++v))=build (block a u v)++build (tail a u v) := by
  have h : plan (a::(u++v))=block a u v++tail a u v := by
    rw [plan,List.tail_cons,PairRead.split,List.append_assoc,block,tail,List.cons_append]
  rw [ops,h,build,List.flatMap_append];rfl

theorem stage (a : Bool) (u v : Word) :
    (build (block a u v)).foldl Switch.act (state a)=PairRead.partialState (a::u) v := by
  rw [Switch.effect,PairRead.partialState,←PairRead.carried]
  cases a <;> rfl

theorem checkpoint (m : Nat) (a : Bool) (u v : Word) :
    let i := positionAt (build (block a u v)) (build (tail a u v)) m
    let y := run ((encoding m).row (a::(u++v))) (delay m+312*(u.length+1))
    y (i+4)=decide (PairRead.partialState (a::u) v=.first) ∧
    y (i+2)=decide (PairRead.partialState (a::u) v=.third) := by
  have e : 312*(u.length+1)=78*(build (block a u v)).length := by
    rw [Switch.length,block,List.length_cons,PairRead.length]
    omega
  dsimp only
  rw [placed,split,←stage,e]
  exact observe _ _ m a

theorem parity (m : Nat) (w : Word) :
    let z := PairRead.tape (true::w)
    let y := run ((encoding m).row z) (promotion m)
    let i := coord (ops z) m (tap m)
    (Prefix.alarm.eventually ((encoding m).row z) ↔ PairRead.weight w%2=0) ∧
    (Prefix.alarm.eventually (Copy.flip y i) ↔ PairRead.weight w%2=1) := by
  dsimp only
  constructor
  · rw [exact,PairRead.parity,PairRead.weight,PairRead.weight,List.count_cons]
    simp;omega
  have h := redirect m (false::false::false::PairRead.tape w)
  have z : marked (false::false::false::false::PairRead.tape w) ↔ PairRead.weight w%2=1 := by
    change marked (PairRead.tape (false::w)) ↔ _
    rw [PairRead.parity]
    simp [PairRead.weight,List.count_cons]
  exact h.trans z

end Rule30.ForwardLoom.Feed.Pair
