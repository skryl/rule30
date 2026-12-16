import Rule30.PentaVeilPrior

/-! Raw patterns on moving rays recur across phases of a common
Veil board. This statement concerns bare source orbits only. -/
namespace Rule30.Penta.Veil.Echo
open Rotor.Front.Pair.Compass.Queue (Panel)
open Ruler (frame)
set_option Elab.async false
variable {q : Panel} {a b c u v : Nat}

theorem lift (a b c cut n : Nat) (par : a%2=b%2) (odd : c%2=1) :
    ∃ r j, cut≤r ∧ a+2*c*r=b+2^(n+1)*j := by
  induction n with
  | zero =>
    let r := cut+b
    have g : b≤a+2*c*r := by
      have h := Nat.le_mul_of_pos_left r (show 0<2*c by omega)
      unfold r at *
      omega
    have z : (a+2*c*r)%2=b%2 := by rw [Nat.mul_assoc];omega
    exact ⟨r,(a+2*c*r-b)/2,by unfold r;omega,by omega⟩
  | succ n ih =>
    obtain ⟨r,j,l,e⟩ := ih
    by_cases p : j%2=0
    · refine ⟨r,j/2,l,?_⟩
      rw [e,Nat.pow_succ 2 (n+1),Nat.mul_assoc,show 2*(j/2)=j by omega]
    refine ⟨r+2^n,(j+c)/2,Nat.le_trans l (Nat.le_add_right ..),?_⟩
    rw [Nat.mul_add,←Nat.add_assoc,e,Nat.pow_succ 2 (n+1),
      Nat.mul_assoc (2^(n+1)) 2,show 2*((j+c)/2)=j+c by omega,Nat.mul_add]
    rw [show 2*c*2^n=2^(n+1)*c by rw [Nat.pow_succ];ac_rfl,Nat.add_assoc]

theorem later (q : Panel) (a b c cut n : Nat) (par : a%2=b%2) (odd : c%2=1) :
    ∃ δ, cut≤δ ∧ 2*q.P*c ∣ δ ∧
      ∀t,∀i≥q.tap (n+1)+1,frame (q.stream a) (δ+t) i=frame (q.stream b) t i := by
  obtain ⟨r,j,l,e⟩ := lift a b c cut n par odd
  refine ⟨q.P*(2*c*r),?_,⟨r,by ac_rfl⟩,?_⟩
  · have z : 0<q.P := q.e.positive _
    exact Nat.le_trans l (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega))
      (Nat.le_mul_of_pos_left _ z))
  intro t
  rw [Ruler.add,q.offset,e]
  apply Ruler.same
  intro i h
  exact q.periodic _ _ _ i (by omega)

theorem deep (q : Panel) (i : Int) : ∃n : Nat, q.tap (n+1)+1≤i := by
  have e (n : Nat) : q.tap n+↑n≤q.tap 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : q.tap (n+1)<q.tap n := q.decreasing (Nat.lt_succ_self n)
      omega
  refine ⟨(q.tap 0-i).toNat,?_⟩
  have g := e ((q.tap 0-i).toNat+1)
  omega

end Rule30.Penta.Veil.Echo
