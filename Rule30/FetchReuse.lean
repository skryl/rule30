import Rule30.FetchControl

/-!
There are no substitutions in this file. In particular, any sequence
of independent pairs can undergo the XOR, cancellation and transfer
to both original rays of a following reset packet.
-/
namespace Rule30.Fetch
open Diagonal.Packets.Ground (right)

structure Reuse (r : Row) (t : Nat) (j : Int) (s : Bool) (d : Pair)
    : Prop extends Step r t j s d where
  inverted : right r (t+139) (j-199)=(!command s d.2)
  temporary : right r (t+186) (j-267)=toggle s d.1 d.2
  restored : right r (t+191) (j-267)=(d.1 ^^ s)

theorem reuse (s : Bool) (p : Tape) (k : Nat) :
    Reuse (seed s p) (clock k) (edge k) (eval s p k) (p k) := by
  have h := orbit s p k
  have b := inverted h
  have e := first_gate h (p k).1 (p k).2
  have f := second_gate h (p k).1 (p k).2 (toggle (eval s p k) (p k).1 (p k).2)
  have x := e.2.2.2
  have y := f.2.2.2
  have a : skip p k 0=p k := by simp [skip]
  have w := natural h
  rw [a] at w b
  rw [w,← run_add] at x
  rw [no_change h,w,← run_add,← run_add,a,(intact _ _ _).1] at y
  simp only [← run_add,Nat.add_assoc] at b x y
  refine ⟨scan _ _ _,?_,?_,?_⟩
  all_goals unfold right
  · rw [show edge k-199+↑(clock k+139:Nat)=index k-64 by unfold index;omega,b]
  · rw [show edge k-267+↑(clock k+186:Nat)=index k-85 by unfold index;omega,x]
  · rw [show edge k-267+↑(clock k+191:Nat)=index k-80 by unfold index;omega,y]

def train (p : Tape) : Tape := fun i =>
  if i%2=0 then p (i/2) else (false,true)

theorem pair (p : Tape) (k : Nat) : train p (2*k)=p k := by
  rw [train,if_pos (by omega),show 2*k/2=k by omega]

theorem reset (p : Tape) (k : Nat) : train p (2*k+1)=(false,true) := by
  rw [train,if_neg (by omega)]

theorem ready_again (p : Tape) (k : Nat) : eval false (train p) (2*k)=false := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1)=2*k+1+1 by omega,eval_step,reset]
    cases eval false (train p) (2*k+1) <;> rfl

theorem stream (p : Tape) (k : Nat) :
    let r := seed false (train p)
    let t := clock (2*k)
    let a := (p k).1
    let b := (p k).2
    r (lower (2*k))=a ∧ r (upper (2*k))=b ∧
    right r (t+139) (upper (2*k))=(!b) ∧
    right r (t+165) (fresh (2*k))=b ∧
    right r (t+186) (lower (2*k))=(a ^^ b) ∧
    right r (t+191) (lower (2*k))=a ∧
    right r (t+450) (upper (2*k+1))=b ∧
    right r (t+498) (lower (2*k+1))=b ∧
    right r (t+503) (lower (2*k+1))=(!b) := by
  have a := original false (train p) (2*k)
  have b := reuse false (train p) (2*k)
  have c := reuse false (train p) (2*k+1)
  rw [pair] at a
  rw [pair,ready_again] at b
  rw [reset,eval_step,pair,ready_again,
    show clock (2*k+1)=clock (2*k)+312 by unfold clock;omega] at c
  obtain ⟨e,f,g⟩ : command (pick (p k) false) true=(p k).2 ∧
      toggle (pick (p k) false) false true=(p k).2 ∧
      (false ^^ pick (p k) false)=(!(p k).2) := by
    rcases h : p k with ⟨x,y⟩
    cases y <;> exact ⟨rfl,rfl,rfl⟩
  have z := c.xor
  have u := c.temporary
  have v := c.restored
  rw [e,Nat.add_assoc] at z
  rw [f,Nat.add_assoc] at u
  rw [g,Nat.add_assoc] at v
  refine ⟨a.2.1,a.2.2,?_,b.copied,?_,?_,z,u,v⟩
  · simpa [command,upper] using b.inverted
  · simpa [toggle,lower] using b.temporary
  · simpa [lower] using b.restored

def trainLeft : Row := seed false (train (fun _ => (false,false)))

theorem train_fixed (p : Tape) (n : Nat) (h : ∀ k≥n,p k=(false,false))
    (i : Int) (lt : i<edge (2*n)) : seed false (train p) i=trainLeft i := by
  obtain ⟨k,l,hi,e⟩ := locate i (by unfold edge at lt;omega)
  have ge : n≤k/2 := by unfold edge at *;omega
  rw [e,cells _ _ _ _ hi,trainLeft,cells _ _ _ _ hi,train,train,h _ ge]

theorem train_period (i : Int) (lt : i<0) : trainLeft (i-916)=trainLeft i := by
  obtain ⟨k,l,hi,e⟩ := locate i lt
  rw [e,show edge k-458+↑l-916=edge (k+2)-458+↑l by unfold edge;omega,
    trainLeft,cells _ _ _ _ hi,cells _ _ _ _ hi,train,train,
    show (k+2)%2=k%2 by omega]

end Rule30.Fetch
