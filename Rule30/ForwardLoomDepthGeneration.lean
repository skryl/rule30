import Rule30.ForwardLoomDepthTrace

/-! Every generated pass up to exposure occurs on the same
ordinary Queue orbit. In particular, every one of these full
tapes is present before the first possible contact on both rows. -/
namespace Rule30.SparseTag.Depth
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

def command (m n : Nat) := size m m+28*(m-n)

variable (m : Nat) (b : Bool)

theorem generation (d : Nat) (l : d≤rounds m) :
    ∃ n,n≤m ∧ m+1=2^d*(n+1) ∧ rounds n+d=rounds m ∧ core n=core m ∧
      Walk (CTS.initial program (raw m m b)) (command m n) (stage n b) := by
  induction d with
  | zero =>
    exact ⟨m,by omega,by simp,rfl,rfl,by rw [command,Nat.sub_self, Nat.mul_zero];exact initial ..⟩
  | succ d ih =>
    obtain ⟨n,k,e,r,q,w⟩ := ih (by omega)
    have p : n=2*(n/2)+1 := by
      by_cases g : n%2=0
      · have f : rounds n=0 := by rw [show n=2*(n/2) by omega,(even _).2]
        omega
      omega
    let z := n/2
    have s : n=2*z+1 := p
    have a : rounds z+1=rounds n := by rw [s,(odd _).2]
    have c : core z=core n := by rw [s,(odd _).1]
    have f : command m z=command m n+14*(2*z+1+1) := by unfold command;omega
    refine ⟨z,by omega,?_,by omega,c.trans q,?_⟩
    · rw [e,s,Nat.pow_succ,Nat.mul_assoc,show 2*z+1+1=2*(z+1) by omega]
    rw [s] at w
    rw [f,s]
    exact w.compose (reduce z b)

theorem earlier {j : Nat} (l : j≤joint m) :
    elapsed program (raw m m b) j<age m := by
  cases b
  · have h := (interval m).1
    apply Nat.lt_trans _ h
    exact Focus.Path.earlier (loaded m m false) rfl
      (fun u g => (path m false).live u (by unfold index;omega)) (by omega)
  rw [ageEq]
  exact Focus.Path.earlier (loaded m m true) rfl (path m true).live (by unfold index;omega)

theorem physical (d : Nat) (l : d≤rounds m) :
    let c := clock m m b
    ∃ n,m+1=2^d*(n+1) ∧
      let j := command m n
      let u := elapsed program (raw m m b) j
      u<age m ∧ c.State (stage n b) u ∧
        c.parse (c.row u) (3*j) (stream (line n n b))=true := by
  obtain ⟨n,k,e,r,q,w⟩ := generation m b d l
  have a : command m n≤joint m := by
    have := (factor n).1
    unfold command joint prior
    omega
  have g := moving m m b (command m n)
    (fun j f => (path m b).live j (by unfold index;omega))
  dsimp only at g ⊢
  have h : state program (raw m m b) (command m n)=stage n b := w.1
  rw [h] at g
  exact ⟨n,e,earlier m b a,g.1,g.2.1⟩

end Rule30.SparseTag.Depth
