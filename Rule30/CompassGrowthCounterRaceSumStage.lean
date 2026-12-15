import Rule30.CompassGrowthCounterRaceSum

/-!
The current drain is preceded either by the equality mark or
by the end of a cold drain. The separation term now depends on
the last X remainder. A finite scan can recover it implicitly.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
variable {p s m y : Nat}

def Stage (p s m y : Nat) (z : Row) :=
  Gate p s m (m+y) (rest m y) (run z s)

theorem Stage.zero {z : Row} (a : Stage p s m y z) {i : Nat}
    (h : s≤visit p i) (l : i≤m+y) :
    run z (visit p i+1) 6=decide (i≠m+y) := by
  have f := (a.ready.raw h l).1
  rw [look,←run_add,Nat.add_sub_of_le h,Feedback.zero] at f
  rw [run]
  exact (by decide : ∀ u v : Bool,(!u)=v → u=(!v)) _ _ f |>.trans (by simp)

open Center.Reverse (word short)

def End (p s m y : Nat) (z : Row) : Option (Fin 13) → Prop
  | none => s=meet p ∧ m=2 ∧ run z (meet p) 6=true
  | some r => ∃ n,s=finish p n ∧ m+14*(y%13)=n+13*y+39+14*r.val ∧ run z (visit p n+1) 6=false

structure Pass (p s m y : Nat) (r : Option (Fin 13)) (z : Row) : Prop where
  stage : Stage p s m y z
  high : Blank z (edge p)
  top : z (edge p)=true
  past : ∀ n,visit p n<s → send (phase n)=true → run z (visit p n+1) 6=true
  entry : End p s m y z r

variable {r : Option (Fin 13)} {z : Row}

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

theorem Pass.next (a : Pass p s m y r z) (h : 0<y/13) (q : hit (phase y)=false) :
    Pass p (finish p (m+y)) (origin m y) (rebuild y) (some (phase (y/13))) z := by
  have b := a.stage.ready
  have g := spaced (first_ok a.stage.room y) (y/13)
  rw [unfold_probes,Spaced] at g
  have f := b.tail (by omega) g.2 ((flag a.stage.room.1 _).trans q)
  rw [←run_add,gap_end (by omega),tail h,unfold_probes] at f
  refine ⟨⟨opened a.stage.room.1 p y,by omega,f⟩,a.high,a.top,?_,m+y,rfl,?_,a.marker⟩
  · intro n l hot
    by_cases g : visit p n<s
    · exact a.past n g hot
    have e : n≠m+y := by
      intro u
      rw [u,flag a.stage.room.1,q] at hot
      contradiction
    rw [a.stage.zero (by omega) (by unfold finish visit at l;omega),decide_eq_true e]
  exact gap_eq m y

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

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum
