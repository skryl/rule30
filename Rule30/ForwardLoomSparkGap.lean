import Rule30.ForwardLoomSparkLanguage

/-! At the proposed exhaustion time each live input has its own
strictly lower dyadic order. Only the leading U run and the next token
enter this computation. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate, limit → scope

def order (n j : Nat) := 6*countU n j+1

theorem common (n j : Nat) (l : j<n+1) :
    let pre := group true (countU n j)
    ∃u v,input n j=pre++(V++u) ∧ full n=pre++(U++v) := by
  refine ⟨group false (countV n j-1),group true (n-j)++group false (countV n (n+1)),?_,?_⟩
  · unfold input tape
    conv => lhs;rw [show countV n j=(countV n j-1)+1 by unfold countV;omega]
    rfl
  rw [full,input,tape,show countU n (n+1)=countU n j+((n-j)+1) by unfold countU;omega,
    join,List.append_assoc,group.eq_2,List.append_assoc]
  rfl

theorem gap (pre u v : Word) :
    let j := scope 0 pre
    launch 0 (pre++(V++u))+2^(j+1)*(32*digit v)=
      launch 0 (pre++(U++v))+2^(j+1)*(7+32*digit u) := by
  dsimp only
  rw [added,added,Nat.add_right_comm,Nat.add_right_comm _ (launch 0 pre) _]
  rw [Nat.pow_add 2 (scope 0 pre),Nat.mul_assoc (2^(scope 0 pre)),
    Nat.mul_assoc (2^(scope 0 pre)),←Nat.mul_add,←Nat.mul_add]
  rw [concatenate,concatenate,show digit V=digit U+14 by decide,
    show V.length=2 from rfl,show U.length=2 from rfl]
  congr 2
  omega

private theorem parity (a h r s t : Nat) (b : 2^(h+1)∣t)
    (u : r%2=0) (v : s%2=1)
    (e : a+2^h*r=t+2^h*s) : ∃z,a=2^h*z ∧ z%2=1 := by
  obtain ⟨k,rfl⟩ := b
  rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add] at e
  have g : r≤2*k+s := Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos h)
  exact ⟨2*k+s-r,by rw [Nat.mul_sub];omega,by omega⟩

theorem small (n j : Nat) (l : j<n+1) : order n j+4≤3*index n := by
  have g := margin n
  unfold size at g
  unfold order countU
  omega

theorem sample (n j : Nat) (l : j<n+1) :
    ∃u,launch 0 (input n j)+age n=2^(order n j)*u ∧ u%2=1 := by
  obtain ⟨u,v,g,f⟩ := common n j l
  have d := gap (group true (countU n j)) u v
  have p : scope 0 (group true (countU n j))+1=order n j := by
    rw [scope,groupSize,order];omega
  dsimp only at d
  rw [p,←g,←f] at d
  have z := small n j l
  apply parity _ _ (32*digit v) (7+32*digit u) (2^(3*index n)) (Nat.pow_dvd_pow 2 (by omega))
  · omega
  · omega
  have a := arrival n
  omega

end Rule30.ForwardLoom.Spark.Source
