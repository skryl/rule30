import Rule30.QueueDialTriSlots

/-!
The alternate generated symbols are meaningful under one and the
same clock. From the first completed write of a vote until launch
8 its highest differing ray is preserved. Lower sites need not
match. The remaining time across each such fork is identical.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
open Vote (Bits)
open Ruler (frame)

def flipC (v : Bits) := {v with c:= !v.c}
def flipB (v : Bits) := {v with b:= !v.b}
def flipA (v : Bits) := {v with a:= !v.a}

def Fork (v w : Bits) (k j : Nat) :=
  2≤k ∧ k≤8 ∧ j<k+(state w k).tape.length+3 ∧
    age v k≤age v 8 ∧ age v k+age w 8=age w k+age v 8 ∧
    (age w k=age v k+2^j ∨ age v k=age w k+2^j)

variable (v w : Bits)

theorem branches :
    Fork v (flipC v) 2 9 ∧ Fork v (flipB v) 5 14 ∧ Fork v (flipA v) 8 17 := by
  unfold Fork
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem along : ∀i:Fin 9,
    (2≤i.val → Fork v (flipC v) i.val 9) ∧
    (5≤i.val → Fork v (flipB v) i.val 14) ∧
    (8≤i.val → Fork v (flipA v) i.val 17) := by
  unfold Fork
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem intervening (i : Nat) (l : i≤8) :
    (2≤i → Fork v (flipC v) i 9) ∧
    (5≤i → Fork v (flipB v) i 14) ∧
    (8≤i → Fork v (flipA v) i 17) := along v ⟨i,by omega⟩

def delay (v : Bits) (k : Nat) := age v 8-age v k

variable {k j : Nat}

theorem reach (h : Fork v w k j) :
    slot v v k+delay v k=duration v ∧ slot v w k+delay v k=slot v w 8 := by
  rcases h with ⟨a,b,_,g,f,_⟩
  have r := aligned v w k a (by omega)
  have s := aligned v w 8 (by decide) (by decide)
  have u := aligned v v k a (by omega)
  have z := aligned v v 8 (by decide) (by decide)
  have e : slot v v 8=duration v := whenRead v
  unfold delay
  omega

theorem front (h : Fork v w k j) :
    let c := clock v
    Rightmost (c.row (slot v w k)) (c.row (slot v v k)) (c.tap j) := by
  rcases h with ⟨a,b,_,_,_,e⟩
  have u := aligned v v k a (by omega)
  have r := aligned v w k a (by omega)
  dsimp only
  rcases e with l|l
  · rw [show slot v w k=slot v v k+2^j by omega]
    exact (clock v).front _ _
  rw [show slot v v k=slot v w k+2^j by omega]
  have q := (clock v).front (slot v w k) j
  exact ⟨Ne.symm q.1,fun _ e => (q.2 _ e).symm⟩

theorem sameClock (h : Fork v w k j) :
    let c := clock v
    let y := c.row (slot v w k)
    Binary.parse c 13 y k (state w k).tape=true ∧
    frame y (c.P*delay v k)=c.row (slot v w 8) ∧
    Rightmost (c.row (slot v w 8)) (c.row (duration v)) (c.tap j) := by
  obtain ⟨e,g⟩ := reach v w h
  have z := Ruler.front (front v w h) ((clock v).P*delay v k)
  rw [←Fast.Clock.add,←Fast.Clock.add,e,g] at z
  exact ⟨(parses v w k h.1 (Nat.le_trans h.2.1 (by decide))).2,
    ((clock v).add _ _).symm.trans (congrArg (clock v).row g),z⟩

private theorem agreement {c : Fast.Clock} {n : Nat} {x : Row}
    {u : List Bool} (a : j<k+u.length+3)
    (p : Binary.parse c 13 x k u=true) (q : Binary.parse c 13 (c.row n) k u=true)
    (g : ∀i>c.d,x i=c.x i) : ∀i≥c.tap j,x i=c.row n i := by
  rw [Binary.parse,Fast.Clock.check,Fast.Clock.band] at p q
  have z : c.tap (Binary.bits c 13 k u)<c.tap j :=
    c.decreasing (by unfold Binary.bits;omega)
  intro i h
  by_cases b : i≤c.d
  · exact (p i (by omega) b).trans (q i (by omega) b).symm
  exact (g _ (by omega)).trans (c.fixed _ _ (by omega)).symm

theorem forcedFuture (h : Fork v w k j) (x : Row)
    (p : Binary.parse (clock v) 13 x k (state w k).tape=true)
    (g : ∀i>(clock v).d,x i=(clock v).x i) :
    let c := clock v
    Rightmost (frame x (c.P*delay v k)) (c.row (duration v)) (c.tap j) := by
  obtain ⟨q,a,b⟩ := sameClock v w h
  have r := Ruler.same (agreement h.2.2.1 p q g) ((clock v).P*delay v k)
  rw [a] at r
  constructor
  · rw [r _ (Int.le_refl _)]
    exact b.1
  intro i f
  rw [r i (by omega)]
  exact b.2 i f

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tri
