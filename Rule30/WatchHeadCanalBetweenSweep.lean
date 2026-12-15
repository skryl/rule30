import Rule30.WatchHeadCanalBetweenSeed

/-! Reconstruct the whole starting interval. The inverse equation uses
the next value of the center and the present center and east bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between

variable {j i t : Nat} {a b c : List Nat}

def pin (a : List Nat) (j i : Nat) := a[i]!.testBit j

theorem join (ha : i<a.length) (hb : i<b.length) (hc : i<c.length) :
    pin (combine a b c) j i = localRule (pin a j i) (pin b j i) (pin c j i) := by
  have h : i<(combine a b c).length := by simp only [combine,List.length_zipWith]; omega
  unfold pin
  rw [getElem!_pos (combine a b c) i h,getElem!_pos a i ha,getElem!_pos b i hb,getElem!_pos c i hc]
  simp only [combine,List.getElem_zipWith,Nat.testBit_or,Nat.testBit_xor,localRule]

theorem nextBit (l : i<a.tail.length) :
    pin a.tail j i=pin a j (i+1) := by
  unfold pin
  rw [getElem!_pos a.tail i l,List.getElem_tail,getElem!_pos a (i+1) (by simp at l;omega)]

theorem front (l : 0<a.length) : (a.headD 0).testBit j=pin a j 0 := by
  rw [pin,getElem!_pos a 0 l,List.headD_eq_head?_getD,List.head?_eq_getElem?,
    List.getElem?_eq_getElem l]
  rfl

theorem lengths (i : Nat) :
    (tri i).2.length=40-i ∧ 40-i≤(tri i).1.length := by
  induction i with
  | zero => simp [tri]
  | succ i ih =>
    simp only [tri,combine,List.length_zipWith,List.length_tail]
    omega

variable {x : Row} {d : Int}

private theorem undo (s : Row) (i : Int) :
    localRule (step s i) (s i) (s (i+1))=s (i-1) := by
  unfold step
  cases s (i-1) <;> cases s i <;> cases s (i+1) <;> rfl

theorem Seen.fan (s : Seen x d) (r : Choice x d j) (l : i+t<40) :
    pin (tri i).1 j t=run x t (d-↑i) ∧
    pin (tri i).2 j t=run x t (d-↑i-1) := by
  induction i generalizing t with
  | zero =>
    have a := lengths 0
    unfold pin
    rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)]
    simp only [tri,List.getElem_ofFn,Int.natCast_zero,Int.sub_zero]
    rw [uniform r.1,s.east t (by omega),r.2 t (by omega)]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    have h := lengths i
    have f : t<(tri i).2.tail.length := by rw [List.length_tail];omega
    have m := ih (t:=t) (by omega)
    have q := ih (t:=t+1) (by omega)
    simp only [tri]
    rw [join f (by omega) (by omega),nextBit f,q.2,m.2,m.1,run,
      show d-↑(i+1:Nat)=d-↑i-1 by omega]
    refine ⟨rfl,?_⟩
    simpa using undo (run x t) (d-↑i-1)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Between
