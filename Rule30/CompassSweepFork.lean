import Rule30.CompassSweepTwin

/-!
At the first read of the retained output one trajectory chooses k.
The other makes one extra promotion and chooses k+3. These are
opposite words. Both runs retain all records except their own target.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (state)

theorem separates {n k : Nat} (h : valley n k) (a : target n=k) :
    target (twin n k)=k+3 := by
  have v : (twin n k).testBit (k+2)=true := by
    rw [toggle,h.1 _ (by omega)];simp
  have u : (twin n k).testBit (k+1)=true := by rw [away (by omega),h.2.1]
  have l := earlier (k:=k) (n:=n) (by omega) (by omega)
  have p : target (twin n k)≤k+3 := by
    apply minimal <;> rw [away (by omega),h.1 _ (by omega)]
  obtain ⟨x,y⟩ := valid (twin n k)
  by_cases t : target (twin n k)=k
  · rw [t,v] at y;contradiction
  by_cases f : target (twin n k)=k+1
  · rw [f,u] at x;contradiction
  by_cases g : target (twin n k)=k+2
  · rw [g,v] at x;contradiction
  omega

theorem extra {n k : Nat} (h : valley n k) (a : target n=k) :
    zeros (twin n k) (k+3)=path n ∧ path (twin n k)=path n ++ [k+3] := by
  have v : (twin n k).testBit (k+2)=true := by
    rw [toggle,h.1 _ (by omega)];simp
  have u : (twin n k).testBit (k+1)=true := by rw [away (by omega),h.2.1]
  have t : zeros (twin n k) (k+3)=path n := by
    rw [more,v,if_pos rfl,List.append_nil,more,u,if_pos rfl,List.append_nil,
      prefixSame n (by omega),path,a]
  refine ⟨t,?_⟩
  rw [path,more,(valid _).1,if_neg (by decide),separates h a,t]

theorem opposite {n k : Nat} (h : valley n k) (a : target n=k) :
    (state n).record k=true ∧ (state (twin n k)).record k=true ∧
      (state (step n)).record k=false ∧ (state (step (twin n k))).record k=true ∧
      (state (step n)).record (k+3)=false ∧ (state (step (twin n k))).record (k+3)=true ∧
      target n%2≠target (twin n k)%2 := by
  have u := (operands h).2.1
  have v : (state n).record (k+3)=false := by
    rw [Gray.record,h.1 _ (by omega),h.1 _ (by omega)];rfl
  simp only [change,records,separates h a,a,u,v]
  simp <;> omega

namespace Panel
variable (q : Panel)

theorem sum (xs : List Nat) (x : Nat) : (xs ++ [x]).sum=xs.sum+x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_assoc]

theorem timeFork {n k : Nat} (h : valley n k) (a : target n=k) :
    q.time (twin n k)=q.time n+(2*q.delay k-q.last k)+q.last (k+3) ∧
      q.time n+q.last k<q.time (twin n k) := by
  have u := (q.written n).1
  have v := (q.written (twin n k)).1
  have w := (extra h a).1
  rw [a] at u
  rw [separates h a] at v
  have e : q.offset (twin n k) (k+3)=q.offset n k+q.delay k := by
    rw [offset,offset,w,path,a,Sweep.more, h.2.2,if_neg (by decide),List.map_append]
    simp [sum]
  rw [e] at v
  have p := q.fastBound k
  have z := q.fastBound (k+3)
  omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Sweep
