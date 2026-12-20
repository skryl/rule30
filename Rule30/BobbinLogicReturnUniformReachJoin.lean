import Rule30.BobbinLogicReturnUniformReachFive

/-!
All five branches are live simultaneously. Each has at most one
forbidden shift, so the shifts can meet the arbitrary prescribed
sum. Each child mass is then fixed by the sibling law.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
open Branch (jump weight sec)
open Energy (mass)
set_option Elab.async false

def leader (p : Digit) (l w : Tape) (i : Digit) :=
  sec (initial l w (decodeKey p l w i)) p

theorem shifts (b : Digit → Digit) (m : Digit) :
    ∃ f, Branch.sum f=m ∧ ∀ i, f i ≠ b i := by
  let a := b 0+1
  let x := b 1+1
  let y := b 2+1
  have pair (p q m t : Digit) : ∃ e, m-e-t ≠ p ∧ e ≠ q :=
    ⟨if m-(q+1)-t=p then q+2 else q+1,by decide +revert⟩
  obtain ⟨e,u,v⟩ := pair (b 3) (b 4) m (a+x+y)
  refine ⟨Branch.pack a x y e m,Branch.pack.sum ..,?_⟩
  intro i
  have t : ∀ d : Digit,d+1≠d := by decide
  have l : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases l with rfl|rfl|rfl|rfl|rfl
  · exact t _
  · exact t _
  · exact t _
  · exact u
  · exact v

theorem common (n : Digit → Nat) : ∃ a, ∀ i, n i ≤ a := by
  refine ⟨n 0+n 1+n 2+n 3+n 4,?_⟩
  intro i
  have l : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  rcases l with rfl|rfl|rfl|rfl|rfl <;> omega

variable {k : Nat} {w : Tape}

theorem children (f : Strong k) (a : 0<mass w) (z : jump w≠0) (p : Digit)
    (l : Tape) (d m : Digit) :
    ∃ n g, Branch.Compatible g ∧ Branch.sum (Branch.shifts g)=m ∧
      ∀ i, Distinguish k n (i+d) (leader p l w i) (group w i) (g i) := by
  have h (i : Digit) := healthy a z i (phaseAt (i+d) (leader p l w i))
  have r (i : Digit) := room (p:=i+d) (l:=leader p l w i)
    f (h i).1 (h i).2
  let b i := Classical.choose (r i)
  obtain ⟨v,vm,t⟩ := shifts b m
  have g (i : Digit) := Classical.choose_spec (r i) (v i) (t i) (Branch.load v i)
  let n i := Classical.choose (g i)
  have u (i : Digit) := Classical.choose_spec (g i)
  let c i := Classical.choose (u i)
  have e (i : Digit) := Classical.choose_spec (u i)
  obtain ⟨N,s⟩ := common n
  have q : Branch.shifts c=v := funext (fun i => (e i).1)
  refine ⟨N,c,?_,by rw [q,vm],fun i => (e i).2.2.later (s i)⟩
  intro i
  rw [q]
  exact (e i).2.1

theorem join (f : Strong k) (a : 0<mass w) (z : jump w≠0) (p : Digit)
    (l : Tape) (d m : Digit) :
    ∃ n c, jump c=d ∧ weight c=m ∧
      ∀ i, Distinguish k n (i+d) (leader p l w i) (group w i) (sec c i) := by
  obtain ⟨n,g,b,e,t⟩ := children f a z p l d m
  obtain ⟨c,u,v,s⟩ := realize n d m g b e
  exact ⟨n,c,u,v,fun i => (t i).change (s i)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform.Reach
