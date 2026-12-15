import Rule30.ForwardLoomDialSource

/-! Decompose a strobe date by its exact dyadic order.
A balanced record first departs from the positive input at its
own D. This calculation does not read its later frames. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Queue (launch added aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate, limit → scope
open Strike (U D)

def order (m : Nat) := 42*m+4

theorem common (n m : Nat) (l : m≤2*(n+1)) :
    let pre := inputs (Depth.group m)
    ∃u v,raw n true=pre++(frame U++u) ∧ silent n m=pre++(frame D++v) := by
  let z := 3*(n+1)-m-1
  have g : Depth.group (3*(n+1))=Depth.group m++([U]++Depth.group z) := by
    rw [show 3*(n+1)=m+(1+z) by unfold z;omega,Depth.add,Depth.add]
    rfl
  refine ⟨inputs (Depth.group z++[D]++Depth.arm (n+1) true),
    inputs (letters (units m)++letters (fill (2*(n+1)-m))++[none]),?_,?_⟩
  · change inputs (Depth.line (3*(n+1)) (n+1) false)=_
    rw [Depth.line,Depth.arm,g]
    simp [inputs,D,Duel.tag]
  simp [silent,closed,record,SparseTag.body,Depth.group,letters,inputs,D]

private theorem move (pre u v : Bits) :
    let j := scope 0 pre
    launch 0 (pre++(frame D++v))+2^(j+4)*(262143+2^38*digit u)=
      launch 0 (pre++(frame U++u))+2^(j+4)*(2^38*digit v) := by
  dsimp only
  rw [added,added,Nat.add_right_comm,Nat.add_right_comm _ (launch 0 pre) _]
  rw [Nat.pow_add 2 (scope 0 pre),Nat.mul_assoc (2^(scope 0 pre)),
    Nat.mul_assoc (2^(scope 0 pre)),←Nat.mul_add,←Nat.mul_add]
  rw [concatenate,concatenate,show digit (frame U)=digit (frame D)+4194288 by decide,
    show (frame D).length=14 from rfl,show (frame U).length=14 from rfl]
  congr 2
  omega

private theorem parity (a h r s t : Nat) (b : 2^(h+1)∣t)
    (u : r%2=1) (v : s%2=0)
    (e : a+2^h*r=t+2^h*s) : ∃z,a=2^h*z ∧ z%2=1 := by
  obtain ⟨k,rfl⟩ := b
  rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add] at e
  have g : r≤2*k+s := Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos h)
  exact ⟨2*k+s-r,by rw [Nat.mul_sub];omega,by omega⟩

theorem center (n : Nat) (h : Nat) (l : h≤address n) :
    2^h ∣ rank n := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (aligned ..)

theorem sample (n m : Nat) (l : m≤2*(n+1)) :
    ∃u,launch 0 (silent n m)+age n=2^(order m)*u ∧ u%2=1 := by
  obtain ⟨u,v,g,f⟩ := common n m l
  have d := move (inputs (Depth.group m)) u v
  have p : scope 0 (inputs (Depth.group m))+4=order m := by
    rw [scope,Lift.widthIn,Depth.count,order];omega
  dsimp only at d
  rw [p,←f,←g] at d
  have z : order m+1≤address n := by unfold order address index size;omega
  apply parity _ _ (262143+2^38*digit u) (2^38*digit v) _ (center n _ z)
  · omega
  · omega
  have a : launch 0 (raw n true)+age n=rank n := arrival n
  omega

end Rule30.SparseTag.Ratio.Dial
