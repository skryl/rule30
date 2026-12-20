import Rule30.BobbinRelayRailCountInject

/-! A quantitative bound for an arbitrary pair of command words. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1100000

variable {x y : Tape} {a b p w l k : Nat}

theorem records (g : Same x y a b l) (hx : Band x (a+w) p l) (hy : Band y (b+w) p l)
    (s : 0<a) (t : 0<b) (r : cost w≤l) : ∀i<w,x (a+i)=y (b+i) := by
  induction w generalizing a b with
  | zero => intro i h;omega
  | succ w ih =>
    have z := first g hx hy s t (by omega) r
    intro i h
    cases i with
    | zero => exact z
    | succ i =>
      rw [show a+(i+1)=a+1+i by omega,show b+(i+1)=b+1+i by omega]
      rw [show a+(w+1)=a+1+w by omega] at hx
      rw [show b+(w+1)=b+1+w by omega] at hy
      exact ih (g.next z) hx hy (by omega) (by omega) (by unfold cost at *;omega) i (by omega)

theorem hasPulse (h : Holds x a k) :
    trace x a 7=pulse ∧ state (passes x (7*(k+1))) a=hot := by
  induction k generalizing x with
  | zero =>
    rw [Holds,zero,show length 0=7+1 by rfl,join] at h
    have v := List.append_inj h (size x a 7)
    exact ⟨v.1,(List.cons.inj v.2).1⟩
  | succ k ih =>
    rw [Holds,more,show length (k+1)=7+length k by unfold length;omega,join] at h
    obtain ⟨q,t⟩ := List.append_inj h (size x a 7)
    have b := (ih t).2
    rw [←passes_add,show 7+7*(k+1)=7*(k+1+1) by omega] at b
    exact ⟨q,b⟩

theorem digitAt (q : trace x a 7=pulse) (i : Nat) (u : i<7) :
    state (passes x i) a=phase i := by
  rw [trace,trace,trace,trace,trace,trace,trace] at q
  simp only [pulse,List.cons.injEq] at q
  obtain ⟨a,b,c,d,e,f,g,_⟩ := q
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  exact g

theorem band (h : Holds x a k) (r : l≤7*(k+1)) : Band x a 0 l := by
  intro i u
  rw [Nat.zero_add]
  induction k generalizing x i l with
  | zero => exact digitAt (hasPulse h).1 i (by omega)
  | succ k ih =>
    by_cases t : i<7
    · exact digitAt (hasPulse h).1 i t
    rw [Holds,more,show length (k+1)=7+length k by unfold length;omega,join] at h
    obtain ⟨_,q⟩ := List.append_inj h (size x a 7)
    have b := ih (x:=passes x 7) (i:=i-7) (l:=7*(k+1)) q (by omega) (by omega)
    rw [←passes_add,show 7+(i-7)=i by omega,cycle (i-7) i (by omega)] at b
    exact b

theorem cutoff (h : ∀ i<a, x i=y i) (k : Nat) : state (passes x k) a=state (passes y k) a := by
  apply before
  induction k with
  | zero => exact h
  | succ k ih => exact same_prefix ih

theorem common (h : ∀ i<a, x i=y i) (k : Nat) : Same (passes x k) (passes y k) a a l := by
  intro i _;rw [←passes_add,←passes_add,cutoff h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
