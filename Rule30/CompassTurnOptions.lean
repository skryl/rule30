import Rule30.CompassTurnFeedback

/-!
The old bit tested at the candidate is independent of both register
bits. Both target settings arise from honest initial rows. The
physical truth table is also insensitive to every cell below the tag.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn
open Gray (Words state index)
open Ruler (frame)

theorem further {n j : Nat} (h : j=index n) :
    j=index (n+2^(j+3)) ∧
    (state (n+2^(j+3))).record j=(state n).record j ∧
    (state (n+2^(j+3))).record (j+1)=(state n).record (j+1) := by
  let m := n/2^(j+1)
  have e : n+2^(j+3)+1=2^j*(2*(m+4)+1) := by
    rw [show 2*(m+4)+1=2*m+1+8 by omega,Nat.mul_add,←show n+1=2^j*(2*m+1) from starts h,
      Nat.pow_add];omega
  have v := (address e).1
  obtain ⟨a,b⟩ := terms v
  obtain ⟨c,d⟩ := terms h
  rw [(HeadContact.split e).2.2.1,show (m+4)%2=m%2 by omega] at a b
  rw [show (m+4)/2%2=m/2%2 by omega] at b
  exact ⟨v,a.trans c.symm,b.trans d.symm⟩

namespace Panel
variable (q : Panel)

theorem stride (t j k : Nat) :
    q.stream (t+2^j*k) (q.tap j)=(q.stream t (q.tap j) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Bool.eq_not_of_ne (q.cell _ j).1,ih]
    by_cases a : k%2=1
    · simp [a,show (k+1)%2≠1 by omega]
    simp [a,show (k+1)%2=1 by omega]

theorem independent {n j : Nat} (h : j=index n) :
    q.stream (q.before (n+2^(j+3)) j 0) (q.tag j)=
      (!q.stream (q.before n j 0) (q.tag j)) := by
  let d := 2^(j+3)
  let m := 2*(2*(9*(n+1+1))+9*d)+1
  have u := available h 0
  rw [(trials ..).1] at u
  have e : q.before (n+d) j 0=q.before n j 0+d*(9*m) := by
    rw [before,before,date,date,(trials ..).1,(trials ..).1,show n+d+1=n+1+d by omega,
      difference,show 9*d*(2*(2*(9*(n+1+1))+9*d)+1)=d*(9*m) by unfold m;ac_rfl]
    omega
  rw [e,tag,q.stride,decide_eq_true (show 9*m%2=1 by unfold m;omega),Bool.xor_true]

theorem table (j : Nat) (x y z : Bool) (bound : Nat) :
    ∃ n, bound≤n ∧ j=index n ∧
      (state n).record j=x ∧ (state n).record (j+1)=y ∧
      q.stream (q.before n j 0) (q.tag j)=z ∧
      q.stream (q.after n j 0) (q.tag j)=(z ^^ (!x && !y)) := by
  have f (n : Nat) (a : j=index n) (b : (state n).record j=x)
      (c : (state n).record (j+1)=y)
      (t : q.stream (q.before n j 0) (q.tag j)=z) :
      q.stream (q.after n j 0) (q.tag j)=(z ^^ (!x && !y)) := by
    rw [(q.action a).2,b,c,t]
  obtain ⟨n,h,a,b,c,_,_⟩ := all_inputs j x y (state bound)
  rw [Gray.rankAt] at h
  by_cases t : q.stream (q.before n j 0) (q.tag j)=z
  · exact ⟨n,h,a,b,c,t,f n a b c t⟩
  obtain ⟨v,r,s⟩ := further a
  have u : q.stream (q.before (n+2^(j+3)) j 0) (q.tag j)=z := by
    rw [q.independent a,Bool.eq_not_of_ne t];simp
  exact ⟨_,Nat.le_trans h (Nat.le_add_right _ _),v,r.trans b,s.trans c,u,f _ v (r.trans b) (s.trans c) u⟩

theorem arbitrary {n j : Nat} (h : j=index n) (x : Row)
    (same : ∀ i>q.tag j, x i=q.stream (q.before n j 0) i) :
    frame x (q.P*(q.after n j 0-q.before n j 0)) (q.tag j)=
      (x (q.tag j) ^^ (!(state n).record j && !(state n).record (j+1))) := by
  let r := q.tag j
  let y := q.stream (q.before n j 0)
  let t := q.P*(q.after n j 0-q.before n j 0)
  have g : frame y t r=(y r ^^ (!(state n).record j && !(state n).record (j+1))) := by
    rw [show frame y t=q.stream (q.after n j 0) from (q.action h).1]
    exact (q.action h).2
  by_cases z : x r=y r
  · have a (i : Int) (lo : r≤i) : x i=y i := by
      by_cases l : i=r
      · rw [l,z]
      exact same i (by omega)
    rw [Ruler.same a t r (Int.le_refl _),g,z]
  have b := (Ruler.front (show Rightmost x y r from ⟨z,same⟩) t).1
  rw [g] at b
  exact (show ∀ a b c d : Bool, a≠b → c≠(b ^^ d) → c=(a ^^ d) by decide) _ _ _ _ z b

end Panel
end Rule30.Rotor.Front.Pair.Compass.Turn
