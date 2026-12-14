import Rule30.CompassTallyGate

/-!
For any A, a selected address is reached by the current marker.
The pulse has to pass all the less significant bits of B. The
selection changes after incrementing B. Every reached address
gets its new digit before the end of the zero command.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open Pulse (Path travel)
open HeadContact (Train single digit)
open Ruler (frame add)

theorem binary {b j m : Nat} (v : b+1=2^j*m) :
    decide (m%2=1)=(!digit b j) ∧ (!decide (m%2=1))=(!digit (b+1) j) := by
  have p := single.visit (n:=b) (i:=j) ((single.scheduled (b+1) j).mpr ⟨m,v⟩)
  have q := (single.armed j m).cycle.2.2
  have f := p.2.2
  rw [Train.install,v] at f
  rw [q,single.read,←v] at f
  have t := p.1
  rw [Train.install,v,single.value] at t
  exact ⟨t,f⟩

namespace Board
variable (q : Board)

def delay (j : Nat) := travel (q.tap j) q.w
def hit (a b j : Nat) := frame (q.row a b) (a+q.delay j)

theorem times (a j : Nat) :
    0<q.delay j ∧ q.delay j+q.L=q.e.duration (q.i+j) ∧
      travel (q.tap j) (q.pulse a)=a+q.delay j := by
  have h := q.positions
  have u := q.below j
  unfold delay travel pulse HeadContact.Train.duration tap w r Train.ray at *
  omega

theorem immediate : q.delay 0=1 := by
  have h := q.positions
  rw [delay,q.first,travel]
  omega

theorem timely {b j : Nat} (v : 2^j ∣ b+1) : q.delay j<q.cost 0 b := by
  have u := (q.times 0 j).2.1
  have h := (q.e.timely (q.i+j)).2.1
  have m : 2^j≤stride b := by
    have := Nat.le_of_dvd (by omega) v
    unfold stride
    omega
  have lo := Nat.mul_le_mul_left q.P m
  rw [Train.spacing,Nat.pow_add,←Nat.mul_assoc] at h
  rw [cost,if_pos rfl,span]
  unfold L P Train.spacing at *
  omega

theorem carry {a : Nat} (h : a≤q.cap) {b j m : Nat} (v : b+1=2^j*m) :
    Path (q.row a b) (q.tap j) (q.pulse a) true ∧
      q.row a b (q.tap j)=decide (m%2=1) := by
  have t : q.epoch b=q.e.phase (2^(q.i+j)*(m*(2*(b+1)+1))) := by
    rw [epoch,rank,stamp,Nat.pow_add,Nat.mul_assoc,←Nat.mul_assoc (2^j),←v]
  have g (k : Int) (u : q.tap j<k) (s : k<q.e.site) : q.epoch b k=false := by
    rw [t]
    exact q.e.clear (q.i+j) _ k u s
  obtain ⟨_,_,e,_,_,_⟩ := q.order h
  have l := q.below j
  have p := q.marker h b
  have f := p.order
  have freeze (k : Int) (lo : q.tap j≤k) (hi : k<q.pulse a) :
      q.row a b k=q.epoch b k :=
    Pulse.hold (fun i il ih => g i (by omega) (by omega))
  refine ⟨⟨by omega,p.first,p.second,?_⟩,?_⟩
  · intro k lo hi
    rw [freeze k (by omega) hi,g k lo (by omega)]
  rw [freeze _ (Int.le_refl _) (by omega),t,tap,q.e.value,odd_mul]

theorem window {a : Nat} (h : a≤q.cap) {b j : Nat} (v : 2^j ∣ b+1) :
    Path (q.row a b) (q.tap j) q.w (flag a) := by
  obtain ⟨m,v⟩ := v
  have p := (q.carry h v).1
  have f := q.gate h b
  have r := q.below j
  have u := f.order
  have l := (q.order h).2.2.2.2.1
  exact ⟨by omega,f.first,f.second,fun i lo hi => p.gap i lo (by omega)⟩

theorem selected {a : Nat} (h : a≤q.cap) (b j : Nat) :
    Path (q.row a b) (q.tap j) q.w (flag a) ↔ 2^j ∣ b+1 := by
  refine ⟨?_,q.window h⟩
  intro f
  obtain ⟨k,m,v⟩ := Ruler.decompose (b+1) (by omega)
  by_cases lt : k<j
  · have e := (q.carry h v).2
    have l := f.gap _ (q.decreasing lt) (Int.lt_of_le_of_lt (q.below k) (q.gate h b).order)
    rw [e,decide_eq_true (show (2*m+1)%2=1 by omega)] at l
    contradiction
  rw [v]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right ..)

/-- At a selected ray, the test at this command literally writes
the current digit XOR the decision bit. A positive A sends zero
first. Its approaching marker sends one A ticks later. -/
theorem circuit {a : Nat} (h : a≤q.cap) {b j : Nat} (v : 2^j ∣ b+1) :
    let x := q.row a b
    let r := q.tap j
    x r=(!digit b j) ∧
      frame x (q.delay j) r=(x r ^^ x q.w) ∧
      q.hit a b j r=(!digit (b+1) j) ∧
      q.hit a b j r=(!x r) ∧
      frame (Pulse.Socket.replace x (q.pulse a) false) (a+q.delay j) r=x r := by
  obtain ⟨m,e⟩ := v
  obtain ⟨p,f⟩ := q.carry h e
  have w := q.window h (show 2^j ∣ b+1 from ⟨_,e⟩)
  have t := (q.times a j).2.2
  have b0 := binary e
  have b1 : q.hit a b j (q.tap j)=(!q.row a b (q.tap j)) := by
    rw [hit,←t,p.send]
    simp
  refine ⟨f.trans b0.1,?_,?_,b1,?_⟩
  · rw [delay,w.send,w.first]
  · rw [b1,f,b0.2]
  have u := p.diagnostic
  rw [t,←show q.hit a b j=frame (q.row a b) (a+q.delay j) from rfl,b1,Bool.not_not] at u
  exact u

theorem complete {a : Nat} (h : a≤q.cap) (b : Nat) :
    ∃ k, (∀ j, Path (q.row a b) (q.tap j) q.w (flag a) ↔ j≤k) ∧
      (∀ j, j≤k → a+q.delay j<a+q.cost 0 b ∧
        q.hit a b j (q.tap j)=(!digit (b+1) j)) ∧
      b%2^(k+1)=2^k-1 ∧ (b+1)%2^(k+1)=2^k ∧
      b/2^(k+1)=(b+1)/2^(k+1) := by
  obtain ⟨k,_,u,f⟩ := single.ripple b
  have l (j : Nat) : 2^j ∣ b+1 ↔ j≤k := (single.scheduled (b+1) j).symm.trans (u j)
  refine ⟨k,fun j => (q.selected h b j).trans (l j),?_,f⟩
  intro j hj
  have v := (l j).mpr hj
  exact ⟨Nat.add_lt_add_left (q.timely v) _,(q.circuit h v).2.2.1⟩

end Board
end Rule30.Rotor.Front.Pair.Compass.Tally
