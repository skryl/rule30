import Rule30.CompassGrowthCounterRaceChaseTimer

/-!
Every continuing instruction, including both transfers, has
a positive bounded duration. The next zero of the station
clock names exactly the next source instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
open Stop (detector)
variable {p : Nat} {c : State p} {a : Pair} {e : Spare} {z : Row}

def active (c : State p) := c.pc≠.stop ∧ c.pc≠.bonus

theorem At.classify (u : At p c a e z) :
    (c.pc=.stop ∧ Soon z) ∨ (c.pc=.bonus ∧ ∀ i,¬detector.fires (run z i)) ∨
    (active c ∧ Advances c a e z) := by
  cases u with
  | check x y i g b => exact .inr (.inr ⟨by simp [active,test],compare y g b⟩)
  | down g i b =>
    refine .inr (.inr ⟨?_,Chase.down g b⟩)
    simp only [active,drain];split <;> simp
  | upX g i b d => exact .inr (.inr ⟨by simp [active,extra],carry g b d⟩)
  | reload g h q i b =>
    refine .inr (.inr ⟨?_,Chase.reload g h q b⟩)
    simp only [active,Sum.back];split <;> simp
  | upY g h q i b => exact .inr (.inr ⟨by simp [active,give],Chase.upY g h q b⟩)
  | tune g h q i b =>
    refine .inr (.inr ⟨?_,adjust g h q b⟩)
    simp [active,Sum.tune,adjustPC,if_neg (Nat.ne_of_gt (Nat.sub_pos_of_lt b))]
  | stop x y b => exact .inl ⟨rfl,b⟩
  | more b =>
    refine .inr (.inl ⟨rfl,?_⟩)
    intro i
    rw [←run_add,Stop.fires]
    exact (heldAfter b (by decide) _).1.quiet (by decide) (by unfold color;omega)

theorem noMark {t : Nat} {o : Order p} (h : issue c.pc e a z=o) (l : t<o.ticks)
    (v : (travel (mark c.pc e a) z t).wait.val=0) : t=0 := by
  by_cases g : t=0
  · exact g
  rw [depart h (by omega) (by omega),pending] at v
  dsimp only at v
  omega

theorem At.instruction (u : At p c a e z) (b : active c) :
    ∃ d a' e',0<d ∧ d≤286 ∧
    travel (mark c.pc e a) z d=mark (Two.step (program p) c).pc e' a' ∧
    At p (Two.step (program p) c) a' e' (run z d) ∧
    ∀ t<d,((travel (mark c.pc e a) z t).wait.val=0 → t=0) ∧
      ¬signal (travel (mark c.pc e a) z t) ∧ ¬detector.fires (run z t) := by
  rcases u.classify with ⟨f,_⟩|⟨f,_⟩|⟨_,f⟩
  · exact False.elim (b.1 f)
  · exact False.elim (b.2 f)
  let o := issue c.pc e a z
  have g : 0<o.ticks ∧ o.ticks≤286 := bounded ..
  refine ⟨o.ticks,arriveTeam o a,o.save,g.1,g.2,?_,f.2.1,?_⟩
  · rw [arrival (show issue c.pc e a z=o from rfl)]
    exact congrArg (fun pc => mark pc o.save (arriveTeam o a)) f.1
  exact fun _ l => ⟨noMark (c:=c) rfl l,busy rfl b.1 l,f.2.2 _ l⟩

theorem asleep (p : Nat) (a : Pair) (e : Spare) (z : Row) (t : Nat) :
    ¬signal (travel (mark (p:=p) .bonus e a) z t) := by
  induction t generalizing z a e with
  | zero => exact fun f => by cases f.2
  | succ t ih => exact ih (next a) 0 (step z)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
