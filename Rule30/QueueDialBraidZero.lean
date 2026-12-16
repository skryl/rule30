import Rule30.QueueDialBraidSeal

/-! A concrete all-future certificate for the depth-zero pair.
Both successful singleton edits disagree with a half-turn at site
−26. That is strictly between the head and the next tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Ruler (frame)
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def base (y : Bool) := if y then 0xc0079fca else 0xa0079fca
def now (y : Bool) := if y then 0xb65a622c else 0xd8e646c1
def later (y : Bool) := if y then 0xb65a620b else 0xd8e646f2

variable (x y : Bool)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem baseRow (q : x≠y) : Top (row 0 x y) (-27) (base y) := by
  have p : ∀i : Fin 32,row 0 x y (-27+↑i.val)=(base y).testBit i.val := by
    cases x <;> cases y <;> simp at q <;> decide +kernel
  intro i
  by_cases l : i<32
  · exact p ⟨i,l⟩
  have h := clear 0 x y 0 (-27+↑i) (by omega)
  rw [Ruler.origin] at h
  rw [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by cases y <;> decide : base y<2^32) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem readDate (q : x≠y) : tick 0 x y 1=(if y then 13677 else 13689) := by
  cases x <;> cases y <;> simp at q <;> decide +kernel

theorem stepCheck : Fast.Film.Checks (base y) 32 14 8192 (base y ^^^ 1) := by
  cases y <;> decide +kernel

private theorem locate (c : Fast.Clock) {v : Nat} (h : c.P=1) (g : Top c.x (-27) v)
    (k : Fast.Film.Checks v 32 14 8192 (v ^^^ 1)) : c.tap 13= -27 := by
  apply c.locate g
  rw [h,show (1:Nat)*2^13=8192 from rfl]
  exact Fast.Film.verify k

theorem lowerTap (q : x≠y) : (clock 0 x y).tap 13= -27 :=
  locate _ rfl (baseRow x y q) (stepCheck y)

theorem readRow (q : x≠y) :
    Top (frame (row 0 x y) (tick 0 x y 1)) (-27) (now y) ∧
    Top (frame (row 0 x y) (tick 0 x y 1+4096)) (-27) (later y) := by
  have a : Ray.walk (base y) (tick 0 x y 1)=now y := by
    apply Fast.Film.verify (w:=32) (n:=15)
    rw [readDate x y q]
    cases y <;> decide +kernel
  have b : Ray.walk (base y) (tick 0 x y 1+4096)=later y := by
    apply Fast.Film.verify (w:=32) (n:=15)
    rw [readDate x y q]
    cases y <;> decide +kernel
  rw [←a,←b]
  exact ⟨(baseRow x y q).run _,(baseRow x y q).run _⟩

private theorem criterion (c : Fast.Clock) (p : c.P=1) (u : c.tap 13= -27)
    (a : Nat) (h : Top (frame c.x a) (-27) (now y))
    (g : Top (frame c.x (a+4096)) (-27) (later y)) :
    defect c 12 a (fun i => frame c.x a i ^^ decide (i=c.tap 12)) := by
  have z : frame c.x (a+4096) (-22)≠frame c.x a (-22) := by
    change frame _ _ (-27+↑(5:Nat))≠frame _ _ (-27+↑(5:Nat))
    rw [g,h]
    cases y <;> decide
  have r : -22≤c.tap 12 := by
    apply Int.le_of_not_gt
    intro l
    have v := (Reach.shifted c 12 a).2 _ l
    rw [Nat.add_comm,Reach.slot,p,show (1:Nat)*2^12=4096 from rfl] at v
    exact z v
  refine ⟨-26,?_,?_⟩
  · change c.tap 13< -26
    rw [u];decide
  dsimp only
  rw [decide_eq_false (by omega),Bool.xor_false,Reach.slot,p,
    show (1:Nat)*2^12=4096 from rfl]
  intro f
  exact (by cases y <;> decide : (now y).testBit 1≠(later y).testBit 1)
    ((h 1).symm.trans (f.trans (g 1)))

theorem sampleSeal (q : x≠y) : sealed 0 x y 1 :=
  criterion y (clock 0 x y) rfl (lowerTap x y q)
    (tick 0 x y 1) (readRow x y q).1 (readRow x y q).2

theorem disabled (q : x≠y) (d : Nat) (l : d≤2) (t : Nat) :
    read 0 d (frame (edit 0 x y 1) t)=false :=
  permanent _ _ _ _ (Nat.le_refl _) (sampleSeal x y q) d l t

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
