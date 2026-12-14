import Rule30.Quad.GliderTrack

/-!
Prepare a desired lower half-line at a specified time with a fixed
initial upper half-line. The formula is pointwise effective. One
step is inverted by a descending scan starting at the split. -/
namespace Rule30.Quad.Glider.Courier
open Packet Ruler

def paste (x y : Row) (j : Int) : Row := fun k => if k<j then y k else x k

theorem tick (x : Row) (j : Int) :
    frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
  simp only [frame,step,run]
  congr 1 <;> congr 1 <;> omega

theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> decide

def scan (x y : Row) (j : Int) : Nat → Bool × Bool
  | 0 => (x j,x (j+1))
  | n+1 =>
    let v := scan x y j n
    (localRule (y (j-↑(n+1:Nat))) v.1 v.2,v.1)

def pull (x y : Row) (j : Int) : Row := fun k =>
  if k<j then (scan x y j (j-k).toNat).1 else x k

variable {x y : Row} {j : Int}

theorem scan_pair (x y : Row) (j : Int) (n : Nat) :
    (pull x y j (j-↑n),pull x y j (j-↑n+1))=scan x y j n := by
  induction n with
  | zero => simp [pull,scan,show ¬j+1<j by omega]
  | succ n ih =>
    have e : pull x y j (j-↑(n+1:Nat))=(scan x y j (n+1)).1 := by
      rw [pull,if_pos (by omega),show (j-(j-↑(n+1:Nat))).toNat=n+1 by omega]
    rw [e,show j-↑(n+1:Nat)+1=j-↑n by omega,scan,←ih]

theorem pull_low (x y : Row) (j : Int) : Below (frame (pull x y j) 1) y j := by
  intro k hk
  let n := (j-k-1).toNat
  have a := scan_pair x y j n
  have b := scan_pair x y j (n+1)
  rw [scan,←a,show j-↑(n+1:Nat)=k by unfold n;omega,
    show j-↑n=k+1 by unfold n;omega] at b
  rw [tick,show k+2=k+1+1 by omega]
  exact (congrArg (fun pair => localRule pair.1 (pull x y j (k+1))
    (pull x y j (k+1+1))) b).trans (cancel _ _ _)

theorem pull_high (x y : Row) (j : Int) : ∀ k≥j,pull x y j k=x k := by
  intro k hk
  rw [pull,if_neg (by omega)]

theorem pull_same (u : Row) (a : x j=y j) (b : x (j+1)=y (j+1)) :
    Below (pull x u j) (pull y u j) j := by
  have c (n : Nat) : scan x u j n=scan y u j n := by
    induction n with
    | zero => rw [scan,scan,a,b]
    | succ n ih => rw [scan,scan,ih]
  intro k hk
  rw [pull,pull,if_pos hk,if_pos hk,c]

def rewind (x y : Row) (j : Int) : Nat → Row
  | 0 => paste x y j
  | t+1 => pull x (rewind (frame x 1) y j t) j

theorem rewind_high (x y : Row) (j : Int) (t : Nat) : ∀ k≥j,rewind x y j t k=x k := by
  cases t with
  | zero =>
    intro k hk
    rw [rewind,paste,if_neg (by omega)]
  | succ t => exact pull_high _ _ _

theorem unwind (x y : Row) (j : Int) (t : Nat) :
    frame (rewind x y j (t+1)) 1=rewind (frame x 1) y j t := by
  funext k
  by_cases e : k<j
  · exact pull_low _ _ _ _ e
  exact (Ruler.same (rewind_high x y j (t+1)) 1 k (by omega)).trans
    (rewind_high _ _ _ _ _ (by omega)).symm

theorem rewind_low (x y : Row) (j : Int) (t : Nat) :
    Below (frame (rewind x y j t) t) y j := by
  induction t generalizing x with
  | zero =>
    rw [origin,rewind]
    intro k hk
    rw [paste,if_pos hk]
  | succ t ih =>
    rw [show frame (rewind x y j (t+1)) (t+1)=
      frame (frame (rewind x y j (t+1)) 1) t by rw [←add,Nat.add_comm 1 t],unwind]
    exact ih _

theorem Below.back (h : Below (frame x 1) (frame y 1) j)
    (a : x j=y j) (b : x (j+1)=y (j+1)) : Below x y j := by
  have pair (n : Nat) : x (j-↑n)=y (j-↑n) ∧ x (j-↑n+1)=y (j-↑n+1) := by
    induction n with
    | zero => simpa only [Int.natCast_zero,Int.sub_zero] using And.intro a b
    | succ n ih =>
      have eq := h (j-↑(n+1:Nat)) (by omega)
      rw [Courier.tick,Courier.tick,show j-↑(n+1:Nat)+1=j-↑n by omega,
        show j-↑(n+1:Nat)+2=j-↑n+1 by omega,ih.1,ih.2] at eq
      rw [show j-↑(n+1:Nat)+1=j-↑n by omega]
      refine ⟨?_,ih.1⟩
      have c := congrArg (fun w => localRule w (y (j-↑n)) (y (j-↑n+1))) eq
      simpa only [cancel] using c
  intro k hk
  have u := (pair (j-k).toNat).1
  rwa [show j-↑(j-k).toNat=k by omega] at u

end Rule30.Quad.Glider.Courier
