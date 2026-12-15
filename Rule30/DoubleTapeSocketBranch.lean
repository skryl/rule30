import Rule30.DoubleTapeSocketClean

/-! A one-cell marker edit makes an earlier checkpoint transfer the
unit. Both low pairs are tested for zero by the next tick. Whenever
the new value wraps, this changes another physical ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
open Ruler
open Direction (Timer)
set_option Elab.async false

variable {x : Row} {m n : Nat}

theorem tests (h : Timer x n false true false) :
    let y := frame x 5922
    (frame y 1 183=y 183 ↔ n=0) ∧
    (frame y 1 181=y 181 ↔ (value x+(decide (n=0)).toNat)%4=0) := by
  have test (z : Row) : frame z 1 181=z 181 ↔ value z=0 := by
    rw [tick,show (181:Int)+1=182 by decide,show (181:Int)+2=183 by decide,
      value,Direction.rawPair]
    cases z 181 <;> cases z 182 <;> cases z 183 <;> decide
  obtain ⟨_,a,b,c,_⟩ := unit h
  dsimp only
  rw [Direction.second.test,test,b,c,a]
  by_cases eq : n=0
  · simp [eq]
  simp [eq]

def marker (m : Nat) := rightCell 201 (Direction.count m)

theorem shorten (h : Timer x n false true false) (lt : m<n) :
    let y := clear x (marker m)
    let t := 129280*m
    let z := frame x (t+5922)
    let w := frame y (t+5922)
    x (marker m)=true ∧ y (marker m)=false ∧ (∀ i≠marker m, y i=x i) ∧
      (∀ s≤t+5922, ∀ i<182, frame x s i=frame y s i) ∧
      Direction.second z=1 ∧ Direction.second w=0 ∧ value w=(value z+1)%4 ∧
      (frame w 1 181≠frame z 1 181 ↔ value z=0 ∨ value z=3) := by
  let y := clear x (marker m)
  obtain ⟨e,a⟩ := h.shorten lt
  change Timer y m false true false at a
  have eq (i : Int) (hi : i<201) : x i=y i :=
    (if_neg (by unfold marker rightCell;omega)).symm
  have stay := unaltered h a (Nat.le_of_lt lt) eq
  have pos := h.remaining (Nat.le_of_lt lt)
  have zero := a.remaining (Nat.le_refl m)
  obtain ⟨_,c,d,f,_⟩ := unit pos
  obtain ⟨_,p,q,g,_⟩ := unit zero
  rw [decide_eq_false (by omega : n-m≠0)] at c
  rw [decide_eq_true (by omega : m-m=0)] at p
  rw [c] at d f
  rw [p] at q g
  have same := common h a (Nat.le_of_lt lt) eq (129280*m) (by omega)
  have low : value (frame y (129280*m))=value (frame x (129280*m)) := by
    rw [value,value,same _ (by decide),same _ (by decide)]
  change value (frame (frame y (129280*m)) 5922)=_ at g
  rw [low] at g
  have write : value (frame y (129280*m+5922))=(value (frame x (129280*m+5922))+1)%4 := by
    rw [Ruler.add y,Ruler.add x,g,f]
    simp
  refine ⟨e,if_pos rfl,fun _ ne => if_neg ne,stay,?_,?_,write,?_⟩
  · rw [Ruler.add];exact d
  · rw [Ruler.add];exact q
  have base := stay (129280*m+5922) (Nat.le_refl _) 181 (by decide)
  let z := frame x (129280*m+5922)
  let w := frame y (129280*m+5922)
  have test (z : Row) : frame z 1 181=(z 181 ^^ decide (value z≠0)) := by
    rw [tick,show (181:Int)+1=182 by decide,show (181:Int)+2=183 by decide,
      value,Direction.rawPair]
    cases z 181 <;> cases z 182 <;> cases z 183 <;> decide
  change frame w 1 181≠frame z 1 181 ↔ value z=0 ∨ value z=3
  change z 181=w 181 at base
  change value w=(value z+1)%4 at write
  rw [test,test,write,←base,value,Direction.rawPair]
  cases z 181 <;> cases z 182 <;> cases z 183 <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket.Transfer
