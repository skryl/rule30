import Rule30.LampRenewAlarm

/-!
Twelve observations are necessary for exact launch detection on a
single row. The sites may be arbitrary integers, with no contiguity
or east-only restriction. The argument uses only active inputs.
-/
namespace Rule30.Quick.LampRenew

open LampLoop (alter alter_row)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {f : Row → Prop} {s : List Int} {x y : Nat}

private theorem launch (h : Exact f) (a : Pace.Active x) : f (row x) ↔ changes x=true := by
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

private theorem tap (h : Exact f) (r : Reads s f) (k x : Nat) (a : Pace.Active x)
    (b : Pace.Active (x ^^^ 2^k)) (p : changes x=true) (q : changes (x ^^^ 2^k)=false) :
    (1:Int)+↑k∈s := by
  have m : ¬f (row (x ^^^ 2^k)) := fun e => Bool.noConfusion (q.symm.trans ((launch h b).mp e))
  rw [←alter_row] at m
  obtain ⟨i,l,d⟩ := distinguish r ((launch h a).mpr p) m
  by_cases e : i=1+↑k
  · exact e ▸ l
  exact False.elim (d (if_neg e).symm)

/-- Ten individual witnesses. Each pair differs only on the named
site. Both rows already have an active register at time zero. -/
theorem essential (h : Exact f) (r : Reads s f) :
    ∀ i∈([3,4,5,6,7,8,9,10,11,12] : List Int), i∈s := by
  intro i l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact tap h r 2 11 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 3 11 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 4 107 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 5 91 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 6 59 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 7 27 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 8 507 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 9 43 (by decide) (by decide) (by decide) (by decide)
  · exact tap h r 10 11 (by decide) (by decide) (by decide) (by decide)
  exact tap h r 11 11 (by decide) (by decide) (by decide) (by decide)

private theorem register (h : Exact f) (r : Reads s f) :
    (1:Int)∈s ∨ (2:Int)∈s := by
  have a : Pace.Active 243 := by decide
  have p := (launch h (x:=61787) (by decide)).mpr (by decide)
  have q : ¬f (run (row 243) 8) := by
    intro d
    obtain ⟨j,e,g⟩ := (h _ a 8).mp d
    rw [show j=1 by omega] at g
    exact Bool.noConfusion (g.symm.trans (by decide : changes (word 243 1)=false))
  rw [a.1.pass] at q
  have e : row (Quick.next 243)=alter 2 (alter 1 (row 61787)) := by
    rw [show alter 1 (row 61787)=row (61787 ^^^ 1) from alter_row _ 0,
      show alter 2 (row (61787 ^^^ 1))=row ((61787 ^^^ 1) ^^^ 2) from alter_row _ 1]
    rfl
  rw [e] at q
  obtain ⟨i,l,d⟩ := distinguish r p q
  by_cases b : i=2
  · exact Or.inr (b ▸ l)
  by_cases c : i=1
  · exact Or.inl (c ▸ l)
  rw [alter,if_neg b,alter,if_neg c] at d
  exact (d rfl).elim

private theorem shifted (h : Exact f) (r : Reads s f) (x y t k : Nat)
    (a : Pace.Active x) (b : Pace.Active y) (p : changes x=true)
    (step : t≤7) (pos : t>0) (v : sweep y t=x ^^^ 2^k) :
    ∃ i∈s, i≤0 ∨ i=1+↑k := by
  have q : ¬f (run (row y) t) := by
    intro g
    obtain ⟨j,l,_⟩ := (h y b t).mp g
    omega
  obtain ⟨j,l,e⟩ := distinguish r ((launch h a).mpr p) q
  refine ⟨j,l,?_⟩
  by_cases d : j≤0
  · exact Or.inl d
  right
  by_cases u : j=1+↑k
  · exact u
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=1+↑i := ⟨(j-1).toNat,by omega⟩
  rw [b.1.partial t (by omega),v,row,right,right,Nat.testBit_xor,Nat.testBit_two_pow,
      decide_eq_false (by omega),Bool.xor_false] at e
  exact (e rfl).elim

/-- The register alone needs one site. If it has only one, a
second site to its west is needed to rule out the wrong phase. -/
theorem early (h : Exact f) (r : Reads s f) :
    ∃ i∈s, ∃ j∈s, i≤2 ∧ j≤2 ∧ i≠j := by
  rcases register h r with l|l
  · obtain ⟨i,t,w⟩ := shifted h r 59 15 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact ⟨1,l,i,t,by omega,by omega,by omega⟩
  obtain ⟨i,t,w⟩ := shifted h r 491 31 4 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨2,l,i,t,by omega,by omega,by omega⟩

theorem size (a b : List Int) (n : a.Nodup) (p : ∀ i∈a, i∈b) :
    a.length≤b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    obtain ⟨q,h⟩ := List.nodup_cons.mp n
    have l := p i (by simp)
    have g := ih (b.erase i) h (fun j hj => by
      have e : j≠i := fun z => q (z ▸ hj)
      exact (List.mem_erase_of_ne e).mpr (p j (by simp [hj])))
    rw [List.length_erase_of_mem l] at g
    have : 0<b.length := List.length_pos_of_mem l
    rw [List.length_cons]
    omega

theorem minimal (h : Exact f) (r : Reads s f) : 12≤s.length := by
  obtain ⟨i,a,j,b,c,d,e⟩ := early h r
  let t : List Int := [3,4,5,6,7,8,9,10,11,12]
  have p : (i::j::t).Nodup := by
    have z : t.Nodup := by decide
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [t];omega,by simp [t];omega,z⟩
  apply size (i::j::t) s p
  intro k l
  rw [List.mem_cons,List.mem_cons] at l
  rcases l with rfl|rfl|q
  · exact a
  · exact b
  exact essential h r k q

end Rule30.Quick.LampRenew
