import Rule30.DoubleTapePentRadixThreeAlarm

/-! Each of the three accepted bits reaches its own station site at
the very next return. An arbitrary continuation then sees the updated
word. With recirculation, the next three contacts read the same word
serially and the process repeats forever. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Three
open Station (Program deck maps)
open Hub (first second third shift)

def stream (p : Nat → Plan) : Program := fun n => (p n).control

def Digits (x : Row) (a b c : Bool) : Prop := (!x 4)=a ∧ x 6=b ∧ x 7=c
def Reads (x : Row) (a b c : Bool) : Prop :=
  run x 61839 3560=a ∧ run x 64413 2372=b ∧ run x 66987 1184=c

variable {p : Program} {x y : Row} {n : Nat} {i : Value} {q : Plan}

theorem digits (g : Packet x y i) : Digits x (first i) (second i) (third i) :=
  ⟨congrArg Bool.not g.cells.1,g.cells.2⟩

theorem word_digits (i : Value) (a b c : Bool) :
    first (word i a b c)=a ∧ second (word i a b c)=b ∧ third (word i a b c)=c := by
  decide +revert +kernel

theorem ready (g : Station.Ready x p n i) (h : p n=q.control) :
    Round x i q (deck p (n+1)) := by
  have u := g.round
  rw [h] at u
  exact u

theorem rewrite (g : Station.Ready x p n i) (h : p n=q.control) (a b c : Bool) :
    Station.Ready (write x a b c) p (n+1) (word i a b c) ∧ Digits (write x a b c) a b c := by
  have w := (ready g h).written a b c
  have z := digits w
  obtain ⟨u,v,t⟩ := word_digits i a b c
  rw [u,v,t] at z
  exact ⟨w,z⟩

theorem written (g : Station.Ready x p n i) (h : p n=q.control) :
    Digits (run x period) (run x 61839 3560) (run x 64413 2372) (run x 66987 1184) := by
  have z := ready g h
  rw [z.pins.1,z.pins.2.1,z.pins.2.2,←z.natural]
  exact (rewrite g h _ _ _).2

theorem serial {r : Nat → Plan} (g : Station.Ready x (stream r) n i) (k : Nat) :
    Digits (orbit x (k+1)) (run x (period*k+61839) 3560)
      (run x (period*k+64413) 2372) (run x (period*k+66987) 1184) := by
  have h := written (q:=r (n+k)) (g.after k) rfl
  rw [orbit,Nat.mul_succ,run_add,run_add,run_add,run_add]
  exact h

def repeatWord : Plan := ⟨first,first,first⟩

theorem recirculates (i : Value) :
    repeatWord.first i=first i ∧ repeatWord.second i=second i ∧
    repeatWord.third i=third i ∧ repeatWord.next i=i := by
  decide +revert +kernel

theorem retain (g : Station.Ready x p n i) (h : ∀k,n≤k → p k=repeatWord.control) (k : Nat) :
    Station.Ready (orbit x k) p (n+k) i ∧ Reads (orbit x k) (first i) (second i) (third i) := by
  have same (a : Nat) : state (maps p) n i a=i := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [state,maps,h (n+a) (by omega),ih]
      exact (recirculates i).2.2.2
  have z := g.after k
  rw [same] at z
  have b := (ready z (h _ (by omega))).pins
  obtain ⟨u,v,w,_⟩ := recirculates i
  rw [u,v,w] at b
  exact ⟨z,b⟩

theorem reread (g : Station.Ready x p n i) (head : p n=q.control)
    (tail : ∀k,n<k → p k=repeatWord.control) (a b c : Bool) (k : Nat) :
    let z := orbit (write x a b c) k
    Digits z a b c ∧ Reads z a b c := by
  have t := retain (rewrite g head a b c).1 tail k
  have s : Digits (orbit (write x a b c) k) (first (word i a b c))
      (second (word i a b c)) (third (word i a b c)) ∧
      Reads (orbit (write x a b c) k) (first (word i a b c))
        (second (word i a b c)) (third (word i a b c)) := ⟨digits t.1,t.2⟩
  obtain ⟨u,v,w⟩ := word_digits i a b c
  rwa [u,v,w] at s

end Rule30.HiddenTile.Holly.Home.Radix.Three
