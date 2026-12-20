import Rule30.BlankCodeAlign

/-!
Align the nonblank tiles at their first high bit. Their trailing zeros
now include the low prefix of the next tile. In this origin the word
in every nonempty tile agrees with the word at the western edge.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

def Layout (m : Nat) (x : Row) (b : Int) (s : Row) :=
  ∀ k i : Int, 0≤i → i<↑m → x (b+k*↑m+i)=(s k && x (b+i))

def Ends (x : Row) := ∃r : Int, ∀i : Int, r≤i → x i=false

theorem Ends.next (q : Ends x) : Ends (step x) := by
  obtain ⟨r,q⟩ := q
  exact ⟨r+1,fun i h => by rw [step,localRule,q _ (by omega),q _ (by omega),q _ (by omega)];rfl⟩

theorem Ends.after (q : Ends x) (u : Nat) : Ends (run x u) := by
  induction u with
  | zero => exact q
  | succ u ih => exact ih.next

theorem First.normal (f : First m w d) (a : Tiled m w x) (e : Edge x b) :
    ∃s : Row, Layout m x b s := by
  obtain ⟨s,c⟩ := f.align a e
  have l := f.lo
  have r := f.hi
  have z := e.1
  rw [c,show b-b+d=0*↑m+d by simp,place w s _ l r,Bool.and_eq_true] at z
  refine ⟨s,fun k i lo hi => ?_⟩
  rw [c,c]
  by_cases p : i+d<↑m
  · rw [show b+k*↑m+i-b+d=k*↑m+(i+d) by omega,show b+i-b+d=0*↑m+(i+d) by rw [Int.zero_mul];omega,
      place w s k (by omega) p,place w s 0 (by omega) p,z.1,Bool.true_and]
  rw [show b+k*↑m+i-b+d=(k+1)*↑m+(i+d-↑m) by rw [Int.add_mul,Int.one_mul];omega,
    show b+i-b+d=1*↑m+(i+d-↑m) by rw [Int.one_mul];omega,
    place w s (k+1) (by omega) (by omega),place w s 1 (by omega) (by omega),
    f.off _ (by omega) (by omega),Bool.and_false,Bool.and_false,Bool.and_false]

theorem Layout.blocks (q : Layout m x b s) (e : Edge x b) (p : 0<m) (i : Nat) :
    x (b+↑i) = (x (b+↑(i/m*m)) && x (b+↑(i%m))) := by
  have a := q ↑(i/m) 0 (by omega) (by omega)
  rw [Int.add_zero,Int.add_zero,e.1,Bool.and_true] at a
  have d := Nat.mod_lt i p
  have g := q ↑(i/m) ↑(i%m) (by omega) (by omega)
  rw [←Int.natCast_mul,Int.add_assoc,←Int.natCast_add,Nat.mul_comm,Nat.div_add_mod] at g
  rw [Int.natCast_mul,a,g]

theorem Layout.mark (q : Layout m x b s) (p : 8≤m) (a : Mark x b)
    {k : Int} (l : s k=true) : Mark x (b+k*↑m) := by
  have g : word x (b+k*↑m) 8=word x b 8 := by
    apply words_equal
    intro i hi
    rw [q _ _ (by omega) (by omega),l,Bool.true_and]
  rwa [Mark,g]

theorem old_edge (q : Edge x b) (l : 8≤t) : Mark (run x t) (b-↑t) := by
  have z := marker (x:=run x (t-8)) (b:=b-↑t+8) (i:=b-↑t-2) (by
    intro j hj
    rw [←run_add,show b-↑t+8-↑j=b-↑(t-8+j) by omega]
    exact ⟨by omega,(q.after _).1,fun i _ r => (q.after _).2 i r⟩)
  rwa [←run_add,Nat.sub_add_cancel l,Int.add_sub_cancel] at z

end Rule30.BlankCode
