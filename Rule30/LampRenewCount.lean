import Rule30.LampRenewEvery
import Rule30.LampRenewLower

/-!
For all changes of site four, ten eastern data cells and one of the
register copies are necessary. At least two other observations are needed
to distinguish phases. The test has no access to preceding rows.
-/
namespace Rule30.Quick.LampRenew.Every

open LampLoop (alter alter_row)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Exactness restricted to the standard inputs with both copies high. -/
def Accurate (f : Row → Prop) :=
  ∀ x, Pace.Active x → ∀ t, f (run (row x) t) ↔ ∃ i, t=8*i ∧ switch (word x i)=true

theorem accurate : Accurate alarm := fun _ a => reports a.1

variable {f : Row → Prop} {s : List Int} {x : Nat}

private theorem launch (h : Accurate f) (a : Pace.Active x) : f (row x) ↔ switch x=true := by
  have e := h x a 0
  change f (row x) ↔ _ at e
  rw [e]
  constructor
  · rintro ⟨i,q,p⟩
    rw [show i=0 by omega] at p
    exact p
  exact fun p => ⟨0,rfl,p⟩

private theorem distinguish (r : Reads s f) {u v : Row} (p : f u) (q : ¬f v) :
    ∃ i∈s, u i≠v i := by
  apply Classical.byContradiction
  intro bad
  exact q ((r u v (fun i hi => Classical.byContradiction (fun e => bad ⟨i,hi,e⟩))).mp p)

private theorem tap (h : Accurate f) (r : Reads s f) (k x : Nat) (a : Pace.Active x)
    (b : Pace.Active (x ^^^ 2^k)) (p : switch x=true) (q : switch (x ^^^ 2^k)=false) :
    (1:Int)+↑k∈s := by
  have m : ¬f (row (x ^^^ 2^k)) := fun e => Bool.noConfusion (q.symm.trans ((launch h b).mp e))
  rw [←alter_row] at m
  obtain ⟨i,l,d⟩ := distinguish r ((launch h a).mpr p) m
  by_cases e : i=1+↑k
  · exact e ▸ l
  exact False.elim (d (if_neg e).symm)

theorem essential (h : Accurate f) (r : Reads s f) :
    ∀ i∈([3,4,5,6,7,8,9,10,11,12] : List Int), i∈s := by
  intro i l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tap h r 2 27 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 3 11 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 4 15 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 5 15 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 6 59 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 7 27 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 8 15 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 9 15 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 10 11 (by decide) (by decide) (by decide) (by decide)
  exact tap h r 11 11 (by decide) (by decide) (by decide) (by decide)

theorem register (h : Accurate f) (r : Reads s f) : (1:Int)∈s ∨ (2:Int)∈s := by
  have a : Pace.Active 19 := by decide
  have p : f (run (row 19) 8) := (h _ a 8).mpr ⟨1,rfl,by decide⟩
  rw [a.1.pass] at p
  have q : ¬f (row 5091) :=
    fun e => Bool.noConfusion (((launch h (x:=5091) (by decide)).mp e).symm.trans
      (by decide : switch 5091=false))
  have e : row 5091=alter 2 (alter 1 (row (Quick.next 19))) := by
    rw [show alter 1 (row (Quick.next 19))=row 5089 from alter_row _ 0,
        show alter 2 (row 5089)=row 5091 from alter_row _ 1]
  rw [e] at q
  obtain ⟨i,l,d⟩ := distinguish r p q
  by_cases b : i=2
  · exact Or.inr (b ▸ l)
  by_cases c : i=1
  · exact Or.inl (c ▸ l)
  rw [alter,if_neg b,alter,if_neg c] at d
  exact (d rfl).elim

/-- At ticks two and four a reachable row agrees on the entire
positive half with a real launch. -/
theorem phase (h : Accurate f) (r : Reads s f) (t : Nat) (e : t=2 ∨ t=4) :
    ∃ i∈s, i≤0 ∧ wall 0 (-i).toNat ≠ wall t (-i).toNat := by
  let y := if t=2 then 3 else 7
  have test : Pace.Active y ∧ Pace.Active (sweep y t) ∧ switch (sweep y t)=true := by
    unfold y
    rcases e with rfl|rfl <;> decide
  obtain ⟨a,b,c⟩ := test
  have p := (launch h b).mpr c
  have q : ¬f (run (row y) t) := by
    intro g
    obtain ⟨j,k,_⟩ := (h y a t).mp g
    omega
  rw [a.1.partial _ (by omega)] at q
  obtain ⟨i,v,n⟩ := distinguish r p q
  have d : i≤0 := by
    apply Classical.byContradiction
    intro z
    rw [row,state,state,if_neg z,if_neg z] at n
    exact n rfl
  refine ⟨i,v,d,?_⟩
  rw [row,left _ _ d,left _ _ d] at n
  exact n

/-- Tick one on a second input agrees with a real launch at tick
eight throughout sites one through eighteen. -/
theorem wrong (h : Accurate f) (r : Reads s f) :
    ∃ i∈s, 18<i ∨ (i≤0 ∧ wall 0 (-i).toNat ≠ wall 1 (-i).toNat) := by
  have a : Pace.Active 51 := by decide
  have b : Pace.Active 254255 := by decide
  have p := (h _ a 8).mpr ⟨1,rfl,by decide⟩
  have q : ¬f (run (row 254255) 1) := by
    rintro g
    obtain ⟨j,k,_⟩ := (h _ b 1).mp g
    omega
  rw [a.1.pass] at p
  rw [b.1.partial _ (by decide)] at q
  obtain ⟨i,v,n⟩ := distinguish r p q
  refine ⟨i,v,?_⟩
  by_cases d : 18<i
  · exact Or.inl d
  by_cases e : i≤0
  · rw [row,left _ _ e,left _ _ e] at n
    exact Or.inr ⟨e,n⟩
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [row,right,right] at n
  have t : ∀ z : Fin 18, (Quick.next 51).testBit z.val=(sweep 254255 1).testBit z.val := by
    decide +kernel
  exact (n (t ⟨j,by omega⟩)).elim

private theorem repeats (j : Nat) :
    wall 0 j=wall 1 j ∨ wall 0 j=wall 2 j ∨ wall 0 j=wall 4 j := by
  have p : slot j<15 := by unfold slot;split <;> omega
  have t : ∀ i : Fin 15, (trace i.val).testBit 0=(trace i.val).testBit 1 ∨
    (trace i.val).testBit 0=(trace i.val).testBit 2 ∨
    (trace i.val).testBit 0=(trace i.val).testBit 4 := by decide +kernel
  exact t ⟨_,p⟩

theorem clocks (h : Accurate f) (r : Reads s f) :
    ∃ i∈s, ∃ j∈s, i≤0 ∧ (j≤0 ∨ 18<j) ∧ i≠j := by
  obtain ⟨i,l,p,d⟩ := phase h r 2 (Or.inl rfl)
  rcases repeats (-i).toNat with v|v|v
  · obtain ⟨j,m,b⟩ := wrong h r
    rcases b with b|⟨b,q⟩
    · exact ⟨i,l,j,m,p,Or.inr b,by omega⟩
    exact ⟨i,l,j,m,p,Or.inl b,fun e => q (e ▸ v)⟩
  · exact (d v).elim
  obtain ⟨j,m,b,q⟩ := phase h r 4 (Or.inr rfl)
  exact ⟨i,l,j,m,p,Or.inl b,fun e => q (e ▸ v)⟩

theorem minimal (h : Accurate f) (r : Reads s f) : 13≤s.length := by
  obtain ⟨i,a,j,b,c,d,e⟩ := clocks h r
  obtain ⟨k,m,l,g⟩ : ∃ k∈s, 1≤k ∧ k≤2 := by
    rcases register h r with v|v
    · exact ⟨1,v,by decide,by decide⟩
    exact ⟨2,v,by decide,by decide⟩
  let t : List Int := [3,4,5,6,7,8,9,10,11,12]
  have p : (i::j::k::t).Nodup := by
    have z : t.Nodup := by decide
    rw [List.nodup_cons,List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [t];omega,by simp [t];omega,by simp [t];omega,z⟩
  apply LampRenew.size (i::j::k::t) s p
  intro w n
  rw [List.mem_cons,List.mem_cons,List.mem_cons] at n
  rcases n with rfl|rfl|rfl|q
  · exact a
  · exact b
  · exact m
  exact essential h r w q

theorem span (h : Accurate f) (r : Reads s f) (a b : Int)
    (p : ∀ i∈s, a≤i ∧ i≤b) : 19≤b-a+1 := by
  obtain ⟨i,l,g,_⟩ := phase h r 2 (Or.inl rfl)
  obtain ⟨j,m,q⟩ := wrong h r
  have := p i l
  have := p j m
  have := p 12 (essential h r 12 (by decide))
  rcases q with q|⟨u,v⟩
  · omega
  have z : j≤ -6 := by
    have t : ∀ w : Fin 6, wall 0 w.val=wall 1 w.val := by decide
    exact Classical.byContradiction fun e => v (t ⟨(-j).toNat,by omega⟩)
  omega

end Rule30.Quick.LampRenew.Every
