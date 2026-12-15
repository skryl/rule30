import Rule30.ForwardLoomRigidityCarrier

/-! Two matching rays force a whole eastern wedge. In a Fast Clock,
each fixed ray is periodic, so an eventual match implies exact
agreement on the entire upper half-line from time zero. -/
namespace Rule30.ForwardLoom.Rigidity.Carrier
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (c : Carrier) {x : Row} {j : Int} {i d start stop : Nat}

theorem next (h : ∀t≥start,t≤stop → c.Pair x j i d t)
    (t : Nat) (e : start+(c.pick i).lag≤t) (v : t+(c.pick i).look≤stop) :
    c.Pair x (j+1) (i+1) d t := by
  have z : Window x (j+2) (c.pick i).lane (c.offset i+d) start stop :=
    fun t b f => c.pair (h t b f)
  have a := (c.pick i).forced x (j+2) _ _ _ z t e v
  rw [Nat.add_assoc,←(c.columns (d+t) i).2.2] at a
  exact ⟨(h t (by omega) (by omega)).2,by rw [show j+1+1=j+2 by omega];exact a⟩

theorem wedge (h : ∀t≥start,t≤stop → c.Pair x j i d t)
    (m t : Nat) (e : start+10*m≤t) (v : t+31*m≤stop) :
    c.Pair x (j+↑m) (i+m) d t := by
  induction m generalizing t with
  | zero => simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero];exact h t (by omega) (by omega)
  | succ m ih =>
    have a : (c.pick (i+m)).lag≤10 := by cases c.pick (i+m) <;> decide
    have b : (c.pick (i+m)).look≤31 := by cases c.pick (i+m) <;> decide
    rw [show j+↑(m+1:Nat)=j+↑m+1 by omega,←Nat.add_assoc]
    exact c.next (start:=start+10*m) (stop:=stop-31*m)
      (fun u g q => ih _ g (by omega)) t (by omega) (by omega)

theorem fixed {q : Clock} (h : ∀t≥start,c.Pair q.x j i d t) (m t : Nat) :
    frame q.x t (j+↑m)=c.rail (d+t) (i+m) := by
  let b := start+10*m
  let u := q.P*(c.clock*b)
  have p : 0<q.P*c.clock := Nat.mul_pos q.positive (by cases c <;> decide)
  have e : start+10*m≤t+u := by
    unfold u
    rw [←Nat.mul_assoc]
    have := Nat.mul_le_mul_right b p
    unfold b at *
    omega
  have a := c.wedge (stop:=t+u+31*m) (fun t ht _ => h t ht) m (t+u) e (by omega)
  have l := c.noTap h 0
  have r : ∀k≥j,frame q.x u k=q.x k := by
    intro k g
    have z := q.periodic 0 0 (c.clock*b) k (by omega)
    rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,q.zero] at z
    exact z
  rw [←Ruler.same r t _ (show j≤j+↑m by omega),←Ruler.add,Nat.add_comm u t,a.1]
  apply c.same _ rfl
  rw [show d+(t+u)=d+t+c.clock*(q.P*b) by unfold u;ac_rfl,Nat.add_mul_mod_self_left]

end Rule30.ForwardLoom.Rigidity.Carrier
