import Rule30.TwiceRows

/-!
Local and downstream use of the first answer. For the delayed
branch, changing a newly written cell changes the succeeding
carry and second result whenever the incoming carry is live.
For either branch even a simultaneous change on all data rays
feeds through to the second writes, with the incoming borrows held.
-/
namespace Rule30.Twice
open Diamond (Digits borrow slot)
open Diagonal.Packets
open Ground (right)
open Forward (put)

def trial (p : Digits) (k : Nat) (v : Bool) :=
  put (run (seed true p) (atFirst k)) (cell k) v

theorem uses (p : Digits) (k : Nat) (v : Bool) :
    let r := trial p k v
    let c := borrow p true k
    right r 12 (cell k)=(v ^^ c) ∧
    right r 263 (addr (k+1)+10+↑(atFirst k))=(c && !v) ∧
    right r 276 (addr (k+1)+↑(atFirst k))=(p (k+1) ^^ (c && !v)) := by
  let q := alter p k v
  let c := borrow p true k
  have e : borrow q true k=c := borrow_at p k v
  have a := (high true q k).second
  have b := (high true q (k+1)).secondBorrow
  have d := (high true q (k+1)).second
  have f : q k=v := by simp [q,alter]
  have g : q (k+1)=p (k+1) := by simp [q,alter]
  have u : borrow q true (k+1)=(c && !v) := by rw [carry_step,e,f];rfl
  rw [combined,e,f] at a
  rw [u,late,Bool.true_and] at b
  rw [combined,u,g] at d
  dsimp only [trial,right]
  rw [continue_from,continue_from,continue_from,cell]
  have x : atFirst k+12=clock k+216 := by unfold atFirst;omega
  have y : atFirst k+263=clock (k+1)+203 := by unfold atFirst clock;omega
  have z : atFirst k+276=clock (k+1)+216 := by unfold atFirst clock;omega
  rw [x,y,z,
    show addr k+↑(atFirst k)+↑(12:Nat)=addr k+↑(clock k+216:Nat) by omega,
    show addr (k+1)+10+↑(atFirst k)+↑(263:Nat)=addr (k+1)+10+↑(clock (k+1)+203:Nat)
      by omega,
    show addr (k+1)+↑(atFirst k)+↑(276:Nat)=addr (k+1)+↑(clock (k+1)+216:Nat)
      by omega]
  exact ⟨a,b,d⟩

private theorem affine {x y : Row} (j : Int) (t : Nat)
    (h : ∀ i,j<i → i≤j+2*t → x i=y i) :
    right x t j=(x j ^^ y j ^^ right y t j) := by
  induction t with
  | zero => simp [right,run]
  | succ t ih =>
    have a (i : Int) (lo : j<i) (hi : i≤j+2) : right x t i=right y t i := by
      apply light_cone
      intro k s e
      exact h k (by omega) (by omega)
    rw [Ground.step,Ground.step,a (j+1) (by omega) (by omega),a (j+2) (by omega) (by omega),
      ih (fun i l u => h _ l (by omega)),localRule,localRule,Bool.xor_assoc]

theorem live {r : Row} {t : Nat} {j : Int} {b x y : Bool}
    (h : Write r t j b x y) (s : Row)
    (kept : ∀ i,j<i → i≤j+24 → s i=right r (t+204) i) :
    right s 12 j=(s j ^^ y) := by
  have e := affine j 12 (x:=s) (y:=right r (t+204)) kept
  rw [← Ground.add,show t+204+12=t+216 by omega,h.first,h.second] at e
  rw [e]
  cases s j <;> cases b <;> cases x <;> cases y <;> rfl

theorem parallel (d : Digits) (n m : Nat) (s : Row)
    (kept : ∀ j,(∀ i,ray i≠j) → s j=right (array d) (date n m+204) j)
    (i : Nat) (h : i≤n+1) :
    right s 12 (ray i)=(s (ray i) ^^ borrow (dec d) true i) := by
  apply live (simultaneous d m h)
  intro j lo hi
  apply kept
  intro l
  cases i <;> cases l <;> simp only [ray,addr,edge] at * <;> omega

end Rule30.Twice
