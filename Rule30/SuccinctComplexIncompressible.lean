import Rule30.SuccinctComplexMarkers

/-! Every actual NOR compiler output with m inputs contains
enough distinct physical windows to force any exact one-tree
merger to have at least (2^m-1)/191720 bits of code. -/
namespace Rule30.Succinct.Complex.Windows
open Nor
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem distinguish {u : Word} {C P n : Nat} (X : Nat) (l : X<P)
    (size : u.width=(n+1)*P) (h : 0<C) (d : Layout u C P n P)
    (i j : Nat) (a : i<j) (b : j<(n-1)*P)
    (same : ∀k<2*P,u.bit (i+k)=u.bit (j+k))
    (equal : ∀k<2*P,(train n P X).bit (i+k)=(train n P X).bit (j+k)) :
    False := by
  have nn : 0<n := by
    by_cases z : n=0
    · rw [z,Nat.zero_sub,Nat.zero_mul] at b;omega
    omega
  have whole : n*P=(n-1)*P+P := by
    rw [←Nat.succ_mul,show (n-1).succ=n by omega]
  let e := i/P+1
  let t := P-i%P
  have p : 0<P := by omega
  have r := Nat.mod_lt i p
  have y : t≤P := Nat.sub_le _ _
  have z : i+t=e*P := by
    have v := Nat.mod_add_div i P
    unfold t e
    rw [Nat.succ_mul,Nat.mul_comm (i/P) P]
    omega
  have pulse : (train n P X).bit (i+(t+X))=true := by
    rw [trainHigh _ _ _ _ l,←Nat.add_assoc,z]
    refine ⟨?_,?_⟩
    · have f : e<n := (Nat.lt_of_mul_lt_mul_right (by omega : e*P<n*P))
      have g := Nat.mul_le_mul_right P f
      rw [Nat.succ_mul] at g;omega
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l]
  rw [equal _ (by omega),trainHigh _ _ _ _ l] at pulse
  have g := Nat.mod_add_div (j+(t+X)) P
  rw [pulse.2] at g
  let f := (j+(t+X))/P
  have v : j+t=f*P := by unfold f;rw [Nat.mul_comm];omega
  have lt : e<f := Nat.lt_of_mul_lt_mul_right (by omega : e*P<f*P)
  have bd : f<n := Nat.lt_of_mul_lt_mul_right (by omega : f*P<n*P)
  apply apart d h e f (Nat.succ_pos _) lt bd
  · rw [size,Nat.succ_mul];omega
  intro k q
  rw [←z,←v,Nat.add_assoc,Nat.add_assoc j]
  exact same _ (by omega)

theorem singleCost {u : Word} {C P n : Nat} (X : Nat) (l : X<P)
    (size : u.width=(n+1)*P) (h : 0<C) (d : Layout u C P n P)
    (w : Word) (a : Merges u (train n P X) w) : n-1≤191720*w.code.length := by
  let v := train n P X
  have e : u.width=v.width := by rw [size,Nor.length _ _ _ l]
  have z := (physical u v w e a).1
  unfold Sheet.span at z
  rw [Nat.succ_mul] at size
  let starts := fun i => w.width-36-95860*(i+2*P)
  have room : ∀i<(n-1)*P, i+2*P≤u.width := by
    intro i y
    by_cases q : n=0
    · rw [q,Nat.zero_sub,Nat.zero_mul] at y;omega
    have g : n*P=(n-1)*P+P := by rw [←Nat.succ_mul,show (n-1).succ=n by omega]
    omega
  have b : (n-1)*P≤191720*P*w.code.length := by
    apply bound w _ _ (by omega) starts
    · intro i y
      have := room i y
      unfold starts;omega
    intro i j x y same
    have g := agrees u v w e a i j P (room i (by omega)) (room j y)
      starts (fun _ => rfl) same
    apply distinguish X l (by rw [Nat.succ_mul];exact size) h d i j x y
    · exact fun k z => g k z false
    exact fun k z => g k z true
  rw [Nat.mul_assoc,Nat.mul_comm P w.code.length,←Nat.mul_assoc] at b
  exact Nat.le_of_mul_le_mul_right b (by omega)

/-- The single-word obstruction applies to every assignment table,
including the ones used in the full quantified reduction. -/
theorem compiler (m : Nat) (p : Program) (o : Nat) (w : Word)
    (a : Merges (table m p o) (samples m p o) w) : 2^m-1≤191720*w.code.length := by
  obtain ⟨d⟩ := spread m m p o 0
  exact singleCost (start m p o) (fits _ _ _) (tableSize _ _ _) (pos p) d w a

end Rule30.Succinct.Complex.Windows
