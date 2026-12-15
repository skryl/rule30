import Rule30.TwoSixValveTrackPort

/-!
Every request eventually succeeds. Its exact date is selected
by the first sensor hit, with no enumeration of phase dates by
the controller. The previous protected prefix remains intact.
-/
namespace Rule30.Two.Six.Valve.Track
open Arithmetic (Tape)
open Ray.Field (Board Calibrated)

variable {s : Board} {z : Line} {u v w : Port} {n lag i j t : Nat} {goal : Tape}

theorem Valid.reached (h : Valid s u) (f : Found s (u.width+n) z) (goal : Tape) (lag : Nat) :
    ∃ t, First (check s z u n goal) (launch u z lag) t := by
  let b := launch u z lag
  let a := u.now+2^u.width*b
  have y : b≤a := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    (Nat.le_add_left _ _)
  obtain ⟨_,e⟩ := h.1.rays.finds u.width a n goal
  let k := Transit.Front.find s.row 1 s.tap u.width a goal n
  let t := a+2^u.width*k
  have l : b≤t := by unfold t;omega
  have hit : check s z u n goal t=true := by
    rw [h.trial f l]
    refine ⟨⟨b+k,?_⟩,?_⟩
    · unfold t a
      rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add]
    intro j d
    have r := e j d
    simp only [Transit.Front.sample,Nat.one_mul] at r
    exact r
  let x : Tape := fun k => check s z u n goal (b+k)
  obtain ⟨k,g,m⟩ := Scout.least (x:=x) ⟨t-b,by unfold x;rw [Nat.add_sub_of_le l];exact hit⟩
  refine ⟨b+k,Nat.le_add_right _ _,g,?_⟩
  intro j d p
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le d
  exact m w (by omega)

theorem Valid.move (h : Valid s u) (lag n : Nat) (goal : Tape) (inc : Nat) :
    ∃ v, Move s u lag n goal inc v := by
  obtain ⟨_,f⟩ := exists_line h.1 (u.width+n)
  obtain ⟨_,e⟩ := h.reached f goal lag
  exact ⟨_,_,f,_,e,rfl⟩

theorem Move.unique (e : Move s u lag n goal i v) (f : Move s u lag n goal i w) :
    v=w := by
  obtain ⟨_,x,_,a,rfl⟩ := e
  obtain ⟨_,y,_,b,rfl⟩ := f
  rw [x.unique y] at a ⊢
  rw [a.unique b]

theorem Move.result (h : Valid s u) (e : Move s u lag n goal i v) (g : i≤n) :
    Valid s v ∧ v.width=u.width+i ∧ u.now+lag+3≤v.now ∧
    2^u.width ∣ v.now-u.now ∧
    (∀ j, j<n → Pipe.input s v.now (u.width+j)=goal j) ∧
    ∃ z, Found s (u.width+n) z ∧ launch u z lag≤v.now := by
  obtain ⟨z,f,t,a,rfl⟩ := e
  obtain ⟨x,y⟩ := (h.trial f a.1).mp a.2.1
  have l := a.1
  unfold launch at l
  exact ⟨h.claimed f g (by omega) x,rfl,by simp only [claim];omega,x,y,z,f,a.1⟩

theorem Move.kept (h : Valid s u) (e : Move s u lag n goal i v) (g : i≤n) (l : j<u.width) :
    Pipe.input s v.now j=Pipe.input s u.now j := by
  obtain ⟨_,_,a,⟨k,x⟩,_⟩ := e.result h g
  have t := Mux.Boot.preserve h.1 l u.now k
  rw [←x,Nat.add_sub_of_le (by omega)] at t
  exact t

end Rule30.Two.Six.Valve.Track
