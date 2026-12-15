import Rule30.CompassGrowthCounterRaceStorePlan

/-!
An initial equality and every later drain zero write an end
marker. The finite previous-residue flag tells which one supplied
this pass. All later probes remain installed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
open Center.Reverse (word short)

def End (p s m y : Nat) (z : Row) : Option (Fin 13) → Prop
  | none => s=meet p ∧ m=2 ∧ run z (meet p) 6=true
  | some r => ∃ n,s=finish p n ∧ m+r.val=n+13*y+39 ∧ run z (visit p n+1) 6=false

structure Pass (p s m y : Nat) (r : Option (Fin 13)) (z : Row) : Prop where
  stage : Stage p s m y z
  high : Blank z (edge p)
  top : z (edge p)=true
  past : ∀ n,visit p n<s → send (phase n)=true → run z (visit p n+1) 6=true
  entry : End p s m y z r

variable {p s m y : Nat} {r : Option (Fin 13)} {z : Row}

theorem start (p y : Nat) : Pass p (meet p) 2 y none (board p p (plan y)) := by
  refine ⟨⟨begin_at p,by omega,?_⟩,blank p p (plan y),?_,?_,rfl,rfl,?_⟩
  · have a := install p (plan y) (planned p y)
    rw [←unfold_probes]
    exact a
  · rw [board,if_neg (by unfold edge head;omega),upper,if_neg (by unfold edge;omega),
      decide_eq_true (by unfold edge;omega)]
  · intro n l;unfold visit meet at l;omega
  rw [shield _ _ _ (by omega) (by decide)]
  exact (xTest (Nat.le_refl p) (Nat.le_refl p)).1.trans (by simp)

theorem Pass.marker (a : Pass p s m y r z) : run z (visit p (m+y)+1) 6=false := by
  have f := a.stage.roomFor a.stage.bound
  rw [a.stage.zero (by omega) (Nat.le_refl _)]
  simp

theorem Pass.next (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false) :
    Pass p (finish p (m+y)) (restart m y) (y/13) (some (phase y)) z := by
  have b := a.stage.ready
  have g := spaced a.stage.room y
  rw [unfold_probes,Spaced] at g
  have f := b.tail (by omega) g.2 ((flag a.stage.room.1 _).trans q)
  rw [←run_add,gap_end (by omega),rest,if_neg (by omega),unfold_probes] at f
  refine ⟨⟨opened a.stage.room.1 p y,by omega,f⟩,a.high,a.top,?_,m+y,rfl,?_,a.marker⟩
  · intro n l hot
    by_cases g : visit p n<s
    · exact a.past n g hot
    have e : n≠m+y := by
      intro u
      rw [u,flag a.stage.room.1,q] at hot
      contradiction
    rw [a.stage.zero (by omega) (by unfold finish visit at l;omega),decide_eq_true e]
  dsimp [restart,lastX,refill,phase]
  omega

theorem Pass.noRefill (a : Pass p s m y r z) (h : 0<y) (q : hit (phase y)=false)
    {i : Nat} (u : i≤y/13) :
    let w := run z (visit p (refill m y+13*i))
    w 4=false ∧ w 5=false ∧ w 6=false ∧ w 7=true := by
  have b := a.next h q
  have f := b.stage.ready.pins (i:=refill m y+13*i)
    (by unfold finish visit refill;omega) (by unfold restart lastX;omega)
  have g : refill m y+13*i≠restart m y+y/13 := by unfold restart lastX;omega
  rw [look,←run_add,Nat.add_sub_of_le (by unfold finish visit refill;omega),decide_eq_false g] at f
  exact f

private theorem highAt {w : Row} (h : Held w 2) : step w 6=false := by
  have e := (by decide +kernel : ∀ v : Fin 512,(limit 2).testBit v.val=true →
      v.val.testBit 0=true) ⟨word w 6 9,short ..⟩ h.2
  dsimp only at e
  rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at e
  rw [step,h.1 _ (by decide),localRule,e,Bool.true_or]
  decide +kernel

theorem initialBit (a : Pass p s m y none z) {i : Nat} (u : i≤y/13) :
    run z (meet p+143*i) 6=decide (i=0) := by
  obtain ⟨q,w,g⟩ := a.entry
  subst s m
  by_cases h : i=0
  · subst i;simpa using g
  have v : meet p+143*i≤visit p (2+y) := by unfold meet visit;omega
  have b := a.stage.ready
  have mnt := b.mount (by omega)
  rw [run_add,mnt.above (by unfold gap finish;omega),b.ideal.high _ (by unfold ray;omega),
    decide_eq_false h]
  have f := b.ideal.2.after (143*i-1)
  rw [show (meet p+(143*i-1))%11=2 by unfold meet base;omega] at f
  rw [show 143*i=143*i-1+1 by omega,run]
  exact highAt f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store
