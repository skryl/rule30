import Rule30.ReturnWave

namespace Rule30.FastReturn
open Motion ReturnMemory

variable {x : Row} {b : Bool} {m d : Nat}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem nearby : ∀ n : Fin 2, ∀ t : Fin 10, ¬∀ i : Fin 15,
    code (rail destination n.val) (glide.drop t.val) (6*n.val+i.val)=
      Latched.col i.val 0 := by decide +kernel

theorem quiet (h : In x (6*↑(m+1:Nat)) b)
    (p : Left x (6*↑(m+1:Nat)) (rail destination (m+1))) (hd : d<10) :
    ¬alarm.fires (run x d) := by
  intro a
  have u := (alarm_iff.mp a).1
  have f := trace h p hd
  have t (i : Fin 15) :
      code (rail destination m) (glide.drop d) (6*m+i.val)=Latched.col i.val 0 := by
    rw [←f,show 6*↑(m+1:Nat)-6-↑(6*m+i.val:Nat)= -(i.val:Int) by omega]
    exact u i
  by_cases small : m<2
  · exact nearby ⟨m,small⟩ ⟨d,hd⟩ t
  apply distinct (6*m) d hd
  intro i
  exact ((wave m d hd) _ (by omega : 6*m+i.val<16*m+(10-d))).symm.trans (t i)

structure Ready (x : Row) (m : Nat) (b : Bool) : Prop where
  left : Left x (6*(m:Int)) (rail destination m)
  data : In x (6*(m:Int)) b

theorem Ready.next (h : Ready x (m+1) b) : Ready (run x 10) m b := by
  have u := FastReturn.next h.data h.left
  rw [show 6*↑(m+1:Nat)-6=6*(m:Int) by omega] at u
  exact ⟨u.1,u.2⟩

theorem Ready.reports (h : Ready x m b) (t : Nat) :
    alarm.fires (run x t) ↔ 10*m≤t ∧ (t-10*m)%17=0 ∧ b=true := by
  induction m generalizing x t with
  | zero =>
    have a : In x 0 b := by simpa using h.data
    have e : Left x 0 destination := by simpa [rail] using h.left
    simpa using restored ((a.landed e).run t)
  | succ m ih =>
    by_cases lt : t<10
    · simp [quiet h.data h.left lt,show ¬10*(m+1)≤t by omega]
    have e := ih h.next (t-10)
    rw [←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt lt),
      show 10*m≤t-10 ↔ 10*(m+1)≤t by omega,
      show t-10-10*m=t-10*(m+1) by omega] at e
    exact e

end Rule30.FastReturn
