import Rule30.BobbinParityMask

/-! The control events themselves have unbounded minimal periods at one fixed physical phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

variable (c : Clock)

theorem cycle (q m k r : Nat) :
    control c q (m+2^k*r) k=control c q m k := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,copied,ih]

theorem primitive (q k t d : Nat) (h : mixed k (gate c q k)=true)
    (e : ∀ i,t≤i → control c q (i+d) k=control c q i k) : 2^k∣d := by
  by_cases z : d=0
  · rw [z];exact Nat.dvd_zero _
  let j := Gray.index (d-1)
  obtain ⟨m,p⟩ := Gray.boundary (d-1)
  have r : d=2^j*(2*m+1) := by rw [←Nat.sub_add_cancel (by omega : 1≤d)];exact p
  by_cases f : k≤j
  · rw [r]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 f) _
  obtain ⟨l,g⟩ := Nat.exists_eq_add_of_le (by omega : j+1≤k)
  let u := j+l
  have v : k=u+1 := by unfold u;omega
  have repeatAll (i n : Nat) (a : t≤i) : control c q (i+d*n) k=control c q i k := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,e _ (by omega),ih]
  have b : d*2^l=2^u+2^k*m := by
    rw [r,Nat.mul_right_comm,←Nat.pow_add,v,Nat.pow_succ,Nat.mul_add,Nat.mul_one,
      ←Nat.mul_assoc,Nat.add_comm]
  have half (i : Nat) : control c q (t+i+2^u) k=control c q (t+i) k := by
    have s := repeatAll (t+i) (2^l) (by omega)
    rwa [b,←Nat.add_assoc,cycle] at s
  have a : parity (fun i => control c q (t+i) k) (2^k)=true := by
    rw [rotate (fun i => control c q i k) _ (fun i => copied c q i k),←localParity,h]
  rw [show 2^k=2^u+2^u by rw [v,Nat.pow_succ,Nat.mul_two],RawCounter.parity_add] at a
  have same : (fun i => control c q (t+(2^u+i)) k)=(fun i => control c q (t+i) k) := by
    funext i
    rw [Nat.add_comm (2^u),←Nat.add_assoc,half]
  rw [same,Bool.xor_self] at a
  contradiction

theorem active : ∃ q,q<c.P ∧ ∀ k t d,0<d →
    ∃ r i,k≤r ∧ t≤i ∧ control c q (i+d) r≠control c q i r := by
  obtain ⟨q,p,h⟩ := common c
  refine ⟨q,p,fun k t d l => ?_⟩
  obtain ⟨r,g,b⟩ := h (k+d)
  apply Classical.byContradiction
  intro f
  have u := b 0
  rw [Nat.mul_zero,Nat.add_zero] at u
  have v := primitive c q r t d u (fun i a => Classical.byContradiction
    (fun z => f ⟨r,i,by omega,a,z⟩))
  have := Nat.le_of_dvd l v
  have := Nat.lt_two_pow_self (n:=r)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
