import Rule30.TrackSpoolSpindleThreadCheck
import Rule30.TrackSpoolSpindleThreadWest

/-!
A finite number of independent Forward commands with an arbitrary
western continuation. The last command is a Hold. It shields that
continuation for the entire computation and retains the answer.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Rule30.Forward (packet Op reader)
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500

def cut (j : Int) (n : Nat) := j-456*↑n
def Belt (x : Row) (j : Int) (w : Nat → Op) (n : Nat) :=
  ∀k,k<n → Slot x (cut j (k+1)) (w k)
def folded (b : Bool) (w : Nat → Op) (i : Nat) := reader.advance b w i

variable {x : Row} {j : Int} {w : Nat → Op} {b : Bool} {n i k : Nat}

theorem Register.raw (z : Register x j b) : x j=b := by
  have a := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  cases b <;> exact a.symm

theorem Belt.opened (h : Belt x j w n) (z : Register x j b) :
    ∃y,Forward.Ready y j b w ∧ ∀r,r≥cut j n → x r=y r := by
  let y : Row := fun r => if r<cut j n then reader.initial b w (r-j) else x r
  refine ⟨y,?_,fun _ l => (if_neg (by omega)).symm⟩
  constructor
  · intro r l
    rw [show y (j+↑r)=x (j+↑r) by unfold y;rw [if_neg (by unfold cut;omega)]]
    exact z _ l
  intro k r l
  change r<456 at l
  change (packet (w k)).testBit r=y (j-456*(↑k+1)+↑r)
  by_cases a : k<n
  · rw [show y (j-456*(↑k+1)+↑r)=x (cut j (k+1)+↑r) by
      unfold y cut;rw [if_neg (by omega)];congr 1]
    exact h k a r l
  have f := (reader.initialized Forward.valid b w).tape k r l
  change (packet (w k)).testBit r=reader.initial b w (0-456*(↑k+1)+↑r) at f
  unfold y cut
  rw [if_pos (by omega),show j-456*(↑k+1)+↑r-j=0-456*(↑k+1)+↑r by omega]
  exact f

theorem Belt.visit (h : Belt x j w n) (z : Register x j b) (l : i≤n) :
    Register (frame x (312*i)) (cut j i) (folded b w i) ∧
    ∀k,i≤k → k<n → Slot (frame x (312*i)) (cut j (k+1)) (w k) := by
  obtain ⟨y,m,d⟩ := h.opened z
  have f := m.run Forward.valid i
  have e := Ruler.same d (312*i)
  constructor
  · intro r a
    rw [e _ (by unfold cut;omega),frame]
    have u := f.reg r a
    change (Forward.state (folded b w i)).testBit r=
      run y (312*i) (j+↑i*(312-456)+↑r) at u
    rw [show cut j i+↑r+↑(312*i:Nat)=j+↑i*(312-456)+↑r by unfold cut;omega]
    exact u
  intro k g q r a
  rw [e _ (by unfold cut;omega),frame]
  have u := f.tape (k-i) r a
  change (packet (w (k-i+i))).testBit r=
    run y (312*i) (j+↑i*(312-456)-456*(↑(k-i:Nat)+1)+↑r) at u
  rw [Nat.sub_add_cancel g] at u
  rw [show cut j (k+1)+↑r+↑(312*i:Nat)=j+↑i*(312-456)-456*(↑(k-i:Nat)+1)+↑r
    by unfold cut;omega]
  exact u

theorem Belt.shield (h : Belt x j w (n+1)) (z : Register x j b) (y : w n=hold) (l : i≤n+1) :
    Before x (cut j (n+1)) 0 (312*i) := by
  induction i with
  | zero => intro r f;omega
  | succ i ih =>
    rw [Nat.mul_succ]
    apply (ih (by omega)).join (by omega)
    obtain ⟨g,v⟩ := h.visit z (i:=i) (by omega)
    have a := v n (by omega) (by omega)
    rw [y] at a
    by_cases e : i=n
    · subst i
      apply a.last (b:=folded b w n)
      rwa [show cut j (n+1)+456=cut j n by unfold cut;omega]
    apply a.wait (c:=w (n-1))
    rw [show cut j (n+1)+456=cut j (n-1+1) by unfold cut;omega]
    exact v _ (by omega) (by omega)

end Rule30.TrackSpool.Spindle.Thread
