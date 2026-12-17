import Rule30.LampLagWatch

/-!
Delay measured on the physical orbit. The earlier single-site change
is used only to test influence. Neither orbit is edited after launch.
Between launch and the first differing gate the two register copies
are overwritten twice with the same value on both orbits.
-/
namespace Rule30.Quick.LampLag

open LampLoop (alter Cycle)
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000

/-- Read the named physical sites on just one row. -/
def Plan.find (u : Row) : Plan → Fin 4
| .choose i => i
| .ask bit yes no => if u (1+↑bit) then find u yes else find u no

theorem Plan.row (d : Plan) (x : Nat) : d.find (Quick.row x)=d.result x := by
  induction d with
  | choose i => rfl
  | ask bit yes no a b => rw [find,result,a,b,Quick.row,right]

def locate (u : Row) : Fin 4 := plan.find u

def other (u : Row) : Row := alter (1+↑(locate u).val) u

/-- Both rows write 11 at ticks 8 and 16. All gate tests agree
before tick 23. All instruction starts agree before tick 25.
The real computation writes 00 at tick 24 and waits eight extra
ticks for the next instruction. -/
structure Delay (u : Row) : Prop where
  actual : Cycle u
  compare : Rapid (other u)
  repeatWrite : ∀ n<2, run u (8*(n+1)) 1=true ∧ run u (8*(n+1)) 2=true
  sameGate : ∀ t<23, ∀ b, (gate b).fires (run u t) ↔ (gate b).fires (run (other u) t)
  sameStart : ∀ t<25, Pace.clocked.fires (run u t) ↔ Pace.clocked.fires (run (other u) t)
  result : alarm.fires (run u 23) ∧ (gate true).fires (run (other u) 23)
  writes : run u 24 1=false ∧ run u 24 2=false ∧
    run (other u) 24 1=true ∧ run (other u) 24 2=true
  decision : ¬Pace.clocked.fires (run u 25) ∧ Pace.clocked.fires (run (other u) 25) ∧
    Pace.clocked.fires (run u 33)

variable {x : Nat}

theorem cycle (a : Pace.Active x) (d : triple x=true) : Cycle (row x) := by
  simp only [triple,Bool.and_eq_true,Bool.not_eq_true'] at d
  exact LampLoop.cycle a d.1.1 (active d.1.2) ((LampNand.zero_iff _).mpr d.2)

theorem repeated (a : Pace.Active x) (d : triple x=true) :
    ∀ n<2, enable (word x (n+1))=true := by
  simp only [triple,Bool.and_eq_true,Bool.not_eq_true'] at d
  intro n l
  have g : n=0 ∨ n=1 := by omega
  rcases g with rfl|rfl
  · exact (active d.1.2).2
  exact (LampLoop.pair a.1.next.next ((LampNand.zero_iff _).mpr d.2)).1

theorem delay (a : Pace.Active x) (d : triple x=true) : Delay (row x) := by
  have c := cycle a d
  let i := plan.result x
  have m : other (row x)=alter (1+↑i.val) (row x) := by rw [other,locate,Plan.row]
  have e : Rapid (other (row x)) := by rw [m];exact rapid a i (choose a d)
  have q := repeated a d
  have w := e.writes 2 (by decide)
  have p := c.dates
  have v := c.turn.actual.copies
  rw [←run_add,←run_add] at v
  refine ⟨c,e,?_,?_,?_,⟨p.2.2.2.1,w.1⟩,⟨v.1,v.2,w.2⟩,
    p.2.2.2.2.1,(e.starts _ (by decide)).mpr (by decide),p.2.2.2.2.2⟩
  · intro n l
    rw [a.1.round]
    exact ⟨q n l,(a.1.stable _).1.trans (q n l)⟩
  · intro t l b
    rw [m,LampLoop.alter_row]
    have r := opened a i
    have h := a.1.gates b (t/8) (t%8) (by omega)
    have g := r.gateAt b (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at h g
    rw [h,g]
    refine and_congr_right fun f => ?_
    rw [q _ (by omega),r.highs.mp (choose a d) _ (by omega)]
  intro t l
  rw [e.starts t (by omega),Pace.timing a.1]
  have z : enable (word x (t/8))=true ∨ t%8≠1 := by
    by_cases k : t%8=1
    · left
      have h : t/8=0 ∨ t/8=1 ∨ t/8=2 := by omega
      rcases h with h|h|h <;> rw [h]
      · exact a.2
      · exact q 0 (by decide)
      exact q 1 (by decide)
    exact Or.inr k
  rcases z with z|z
  · simp only [z,and_true];omega
  constructor
  · intro k;exact (z k.1).elim
  intro k;exact (z (by omega)).elim

/-- Each block of 176 complete rounds contains one such test. -/
theorem forever (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧ Delay (run (row x) (8*j)) := by
  obtain ⟨j,l,r,a,m,b,d⟩ := LampLoop.triple h n
  refine ⟨j,l,r,?_⟩
  rw [h.round]
  apply delay a
  simp only [triple,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨⟨m,copies b⟩,(LampNand.zero_iff _).mp d⟩

end Rule30.Quick.LampLag
