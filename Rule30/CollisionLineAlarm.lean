import Rule30.CollisionLineSelect

/-! A periodic stationary alarm for one variable input. The
only row-dependent commands before the classifier are unary
literals. Each threshold occurs once in descending order. -/
namespace Rule30.Collision.Tree.Ranges.Line
open Packet TritLatch
variable {Q : Type}

def load (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) : Loader :=
  fun _ => (0,commands p k i n)
def panel (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :=
  (encoding (load p k i n)).row []
def packets (p : Q → Two.Instr Q) (k : Nat) (i : Q) := 2*(list p k i).length+3
def ticks (p : Q → Two.Instr Q) (k : Nat) (i : Q) := 216*packets p k i
def width (p : Q → Two.Instr Q) (k : Nat) (i : Q) :=
  ((encoding (load p k i 0)).data []).length

theorem number (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    (commands p k i n).length=packets p k i := by
  have e (w : List Entry) : (scan n w).length=2*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have z (m h : Bool) : (pair m h).length=2 := by cases m <;> rfl
      rw [show scan n (a::w)=pair a.moving (lower a.x n)++scan n w by rfl,
        List.length_append,ih,z,List.length_cons]
      omega
  rw [commands,List.length_append,e]
  rfl

theorem cappedPanel (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    panel p k i (min k n)=panel p k i n := by
  have g : commands p k i (min k n)=commands p k i n := by
    rw [commands,commands,scan,scan,List.flatMap_def,List.flatMap_def]
    congr 2
    apply List.map_congr_left
    intro e h
    have u := (slots p k i e h).1
    by_cases l : k≤n
    · rw [Nat.min_eq_left l]
      simp [lower,u,Nat.le_trans u l]
    rw [Nat.min_eq_right (by omega)]
  unfold panel load
  rw [g]

theorem common (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n m : Nat) (j : Int)
    (h : j≤ -↑(ticks p k i)) : panel p k i n j=panel p k i m j := by
  unfold panel
  apply TritLatch.independent
  · exact (number p k i n).trans (number p k i m).symm
  change j≤ -216*↑(commands p k i n).length
  rw [number];unfold ticks at h;omega

theorem linear (p : Q → Two.Instr Q) (k : Nat) (i : Q) :
    packets p k i≤2*k+5 ∧ ticks p k i+21≤432*k+1101 := by
  have a := size p k i
  unfold ticks packets
  omega

theorem exact (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n t : Nat) :
    pulse.fires (run (panel p k i n) t) ↔
      ticks p k i+21≤t ∧ (t-(ticks p k i+21))%17=0 ∧ byTick p ⟨i,n,0⟩ k := by
  have e := activated (load p k i n) [] _ (execute p k i n) t
  have c : (!running p ⟨i,n,0⟩ k)=true ↔ byTick p ⟨i,n,0⟩ k := by
    rw [←halt]
    cases running p ⟨i,n,0⟩ k <;> decide
  dsimp only at e
  rw [panel,e,c,show (load p k i n []).2.length=packets p k i from number p k i n]
  rfl

theorem bounded (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    pulse.eventually (panel p k i n) ↔ byTick p ⟨i,n,0⟩ k := by
  constructor
  · rintro ⟨t,h⟩
    exact ((exact p k i n t).mp h).2.2
  intro h
  exact ⟨ticks p k i+21,(exact p k i n _).mpr ⟨Nat.le_refl _,by rw [Nat.sub_self],h⟩⟩

end Rule30.Collision.Tree.Ranges.Line
