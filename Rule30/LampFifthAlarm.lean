import Rule30.LampFifthSync

/-!
Every low alarm from the third round on has a preceding change
of the very same physical command cell. The comparison restores
the immediately preceding value. The earlier gates, the next two
register pairs and the earlier instruction dates all agree.
-/
namespace Rule30.Quick.LampFifth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Time is measured from the boundary 23 ticks before the alarm.
The comparison affects only the indicated site on its launch row. -/
structure Cause (u : Row) : Prop where
  change : run u (choose u) 5≠run u (choose u-1) 5
  restore : trial u (choose u) (choose u)=
    LampLag.restore 5 (run u (choose u-1)) (run u (choose u))
  gates : ∀ d<23, ∀ b, (gate b).fires (run u d) ↔ (gate b).fires (trial u (choose u) d)
  copies : ∀ i : Int, i=1 ∨ i=2 →
    run u 8 i=trial u (choose u) 8 i ∧ run u 16 i=trial u (choose u) 16 i
  clocks : ∀ d<25, Pace.clocked.fires (run u d) ↔ Pace.clocked.fires (trial u (choose u) d)
  low : LampLoop.Branch (run u 16) false
  high : LampLoop.Short (trial u (choose u) 16)
  alarm : Quick.alarm.fires (run u 23) ∧ (gate true).fires (trial u (choose u) 23)
  written : run u 24 1=false ∧ run u 24 2=false ∧ High (trial u (choose u) 24)
  next : ¬Pace.clocked.fires (run u 25) ∧ Pace.clocked.fires (trial u (choose u) 25) ∧
    Pace.clocked.fires (run u 33)

variable {x t : Nat}

theorem change_iff (h : Ready x) (l : t≤7) :
    changed x 4 t=true ↔ run (row x) t 5≠run (row x) (t-1) 5 := by
  rw [h.partial t (by omega),h.partial (t-1) (by omega),show (5:Int)=1+↑(4:Nat) by decide,
    right,right,changed]
  cases (sweep x t).testBit 4 <;> cases (sweep x (t-1)).testBit 4 <;> decide

theorem cause (h : Ready x) (p : mark (Quick.next (Quick.next x))=true) :
    Cause (row x) := by
  let t := choose (row x)
  let y := after x 4 t
  have d : valid x t=true := by rw [show t=schedule x from chosen h];exact every h p
  simp only [valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at d
  obtain ⟨⟨⟨⟨⟨⟨c,m⟩,z⟩,o⟩,a⟩,b⟩,f⟩ := d
  have q : Ready y := by
    refine ⟨o.trans z.symm,?_⟩
    intro g
    rw [←z,show (after x 4 t).testBit 0=false from g,Bool.false_or,Bool.not_eq_true'] at a
    exact a
  have hit := (LampNand.zero_iff _).mpr p
  have r := LampLoop.branch h.next.next hit
  have s : LampLoop.Short (row (Quick.next y)) := LampLoop.short (LampLag.active b) f
  have k : Together (Quick.next x) y :=
    ⟨h.next,q,z.symm,(LampLoop.pair h.next.next hit).1,(LampLag.active b).2⟩
  obtain ⟨l,u⟩ : 1≤t ∧ t≤7 := range (row x)
  have e := (change_iff h u).mp c
  have left : run (row x) 16=row (Quick.next (Quick.next x)) := by
    rw [realRow h (by decide)];exact h.next.pass
  have right : trial (row x) t 16=row (Quick.next y) := by
    rw [afterRow h u (by decide) m];exact q.pass
  have more (n : Nat) : trial (row x) t (16+n)=run (row (Quick.next y)) n := by
    rw [afterRow h u (by omega) m,show 16+n-8=8+n by omega,run_add]
    exact congrArg (fun v => run v n) q.pass
  refine ⟨e,?_,?_,?_,?_,left.symm ▸ r,right.symm ▸ s,?_,?_,?_⟩
  · rw [trial,if_neg (Nat.lt_irrefl _),Nat.sub_self]
    exact (LampLag.restore_ne _ _ _ (Ne.symm e)).symm
  · intro n v w
    by_cases d : n<8
    · exact gateBefore h u d m z w
    rw [realRow h (by omega),afterRow h u (by omega) m]
    exact k.gate w (by omega)
  · intro i g
    rw [h.pass,afterRow h u (by decide) m,left,right]
    obtain ⟨a',b'⟩ := k.writes i g
    rw [h.next.pass,q.pass] at b'
    exact ⟨a',b'⟩
  · intro n v
    by_cases d : n<8
    · exact clockBefore h u d l
    rw [realRow h (by omega),afterRow h u (by omega) m]
    exact k.clock (by omega)
  · rw [show 23=16+7 by decide,run_add,left,more]
    exact ⟨(r.alarm).mpr rfl,s.shorter.1⟩
  · rw [show 24=16+8 by decide,run_add,left,more]
    exact ⟨r.copies.1,r.copies.2,s.copies⟩
  rw [show 25=16+(1+8) by decide,show 33=16+(1+16) by decide,run_add,run_add (row x),
    left,more,r.timing 8 (by decide) (by decide),r.timing 16 (by decide) (by decide)]
  exact ⟨by decide,s.fast.2,rfl⟩

end Rule30.Quick.LampFifth
