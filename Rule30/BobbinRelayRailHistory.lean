import Rule30.BobbinRelayRailReplay

/-!
A diagnostic intervention at the original write, performed once, changes
that operand at every later reading. The unmodified cells reappear too.
The next tick consumes the edited pair in the same OR or NOR gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
open RingScan
set_option Elab.async false

def change (z : Bits) (second v : Bool) : Bits :=
  if second then (z.1,v,z.2.2) else (v,z.2.1,z.2.2)

def changeAt (p : Pair) (f : Frames) (j : Nat) (second v : Bool) : Row :=
  Rec.trial (source p f) (write j) (↑(write j)-↑(ray f j+second.toNat : Nat)) v

theorem restore (x : Tape) {j L : Nat} (l : j<L) (i u : Nat)
    (v : Bool) (hi : i<width (mark j)) :
    run (Rec.trial (row x) (write j) (↑(write j)-↑u) v) (pop L j-write j) (↑(pop L j)-↑i)=
      if i=u then v else run (row x) (write j) (↑(write j)-↑i) := by
  rw [←Rec.placed _ _ _ _ _ _ (Nat.le_of_lt (later l))]
  have h : width (mark j)<width (14*L) := by unfold width mark;omega
  have r := (Rec.elapsed (Rec.edited x u (write j) v) _ _ (3*mark j) 0 i
    (by unfold width;omega) h hi).2
  rw [Nat.add_zero,←popDate l] at r
  refine r.trans ?_
  simp only [passes,Rec.edited,replace,atTime,Cascade.frame,Int.zero_add]

theorem edited (p : Pair) (f : Frames) {j L : Nat} (l : j<L) (second v : Bool) :
    cells (changeAt p f j second v) (pop L j-write j) (pop L j) (ray f j)=
      change (record p f j) second v := by
  have h := bounds f j
  rw [←original,cells,cells,changeAt,source,restore _ l _ _ _ (by omega),
    restore _ l _ _ _ (by omega),restore _ l _ _ _ (by omega)]
  cases second <;> simp [change]

theorem editedGate (p : Pair) (f : Frames) {j L : Nat} (l : j<L) (second v : Bool) :
    result (changeAt p f j second v) (pop L j-write j) (pop L j) (ray f j)=
      gate (change (record p f j) second v) := by
  rw [consumes,edited p f l]

def operand (z : Bits) (second : Bool) := if second then z.2.1 else z.1

theorem test (z : Bits) (second : Bool) :
    gate (change z second (!operand z second))≠gate z ↔ operand z (!second)=false := by
  rcases z with ⟨x,y,b⟩
  decide +revert +kernel

theorem essential (p : Pair) (f : Frames) {j L : Nat} (l : j<L) (second : Bool) :
    let v := !operand (record p f j) second
    result (changeAt p f j second v) (pop L j-write j) (pop L j) (ray f j) ≠
      result (source p f) (pop L j) (pop L j) (ray f j) ↔
    operand (record p f j) (!second)=false := by
  dsimp only
  rw [editedGate p f l,fire p f l,test]

theorem singleSite (p : Pair) (f : Frames) (j : Nat) (second : Bool) (i : Int) :
    let v := !operand (record p f j) second
    changeAt p f j second v i≠run (source p f) (write j) i ↔
      i=↑(write j)-↑(ray f j+second.toNat : Nat) := by
  have e : operand (record p f j) second=
      run (source p f) (write j) (↑(write j)-↑(ray f j+second.toNat : Nat)) := by
    rw [←original]
    cases second <;> rfl
  dsimp only
  rw [changeAt,e]
  by_cases h : i=↑(write j)-↑(ray f j+second.toNat : Nat)
  · subst i;simp [Rec.trial]
  rw [Rec.trial,if_neg h];simp only [ne_eq,not_true_eq_false,false_iff];exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
