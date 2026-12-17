import Rule30.TrackRideCut

/-! Combine the western edge of the register with an edited lane.
This comparison uses the same western supply in every case. -/
namespace Rule30.TrackRide
open TrackBrake (clock view digit Holds iterate)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def join (u : Nat) := 0x12521cb4e7 ||| ((iterate u 73 % 2^37) <<< 40)
def residual (x : Row) (d k p : Nat) := run (cut x d k p) (prepare d-clock k)

variable {x : Row} {d k p : Nat} {b : Bool}

theorem Line.before_cut (h : Line x d b) (k p t : Nat) (a : clock k+t<prepare d) :
    ¬alarm.fires (run (cut x d k p) t) := by
  intro e
  have z := end_bit e
  rw [cut,TrackGraft.left_of_edit _ _ _ _ (by rw [wire,duration];omega),
    ←run_add,h.quiet _ a] at z
  contradiction

theorem Line.common (h : Line x d b) (l : k≤2*d+4) (p : Nat) :
    front (residual x d k p) 0=stock := by
  have c : clock k≤prepare d := by unfold clock prepare;omega
  funext n
  rw [←h.west,front,front,run,run,residual,cut,
    TrackGraft.left_of_edit _ _ _ _ (by rw [wire,duration];omega),
    ←run_add,Nat.add_sub_of_le c]

theorem Line.merge (h : Line x d b) (l : k≤2*d+4) (p u : Nat)
    (e : Holds (view (digit (scar b (TrackBrake.phase k) p)) (84*(2*d+4-k))) 37 u) :
    Field (residual x d k p) (-29) 0 77 (join u) := by
  have c : clock k≤prepare d := by unfold clock prepare;omega
  have q := e.after 73
  rw [←TrackBrake.again,
    show 84*(2*d+4-k)+73=prepare d-clock k by unfold prepare clock;omega] at q
  intro i _ r
  rw [join,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases v : i<40
  · have w := congrFun (h.common l p) (39-i)
    rw [front,run,show (10:Int)-↑(0:Nat)-↑(39-i:Nat)=-29+↑i-↑(0:Nat) by omega] at w
    rw [w,decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    exact (show ∀j : Fin 40,stock (39-j.val)=(0x12521cb4e7:Nat).testBit j.val by decide +kernel)
      ⟨i,v⟩
  rw [decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x12521cb4e7<2^40 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,←q.read _ (by omega),residual,
    ←h.edit (Nat.le_of_eq (Nat.add_sub_of_le c)) _ _ (by omega) (by omega)]
  exact congrArg (run _ _) (by rw [duration];omega)

theorem Line.last (h : Line x d b) (p : Nat) :
    Field (residual x d (2*d+4) p) (-29) 0 77 (join (scar b false p)) := by
  apply h.merge (by omega)
  rw [Nat.sub_self,Nat.mul_zero,TrackBrake.start,
    show TrackBrake.phase (2*d+4)=false by unfold TrackBrake.phase;rw [decide_eq_false (by omega)]]
  exact fun _ _ => rfl

theorem Line.to_register (h : Line x d b) :
    let k := 2*d+4
    let y := run x (pivot d)
    y 3=b ∧ y 6=b ∧ y 8=(!b) ∧ y 36=b ∧
    run (cut x d k (pin b)) 84 3=false ∧ run (cut x d k (pin b)) 84 6=false ∧
    (b=false → run (cut x d k 2) 84 8=false) ∧
    (b=true → run (cut x d k 10) 84 36=false) := by
  have v (p : Nat) := (h.last p).advance 11
  unfold residual at v
  simp only [←run_add,show prepare d-clock (2*d+4)+11=84 by unfold clock prepare;omega] at v
  have e := h.arrive.cells
  rw [←run_add,←duration] at e
  dsimp only
  refine ⟨e.2.1,e.1,e.2.2.1,e.2.2.2.1,?_⟩
  rw [(v _).at_site 43 3 (by decide) (by decide) (by decide),
      (v _).at_site 46 6 (by decide) (by decide) (by decide),
      (v _).at_site 48 8 (by decide) (by decide) (by decide),
      (v _).at_site 76 36 (by decide) (by decide) (by decide)]
  cases b <;> decide +kernel

end Rule30.TrackRide
