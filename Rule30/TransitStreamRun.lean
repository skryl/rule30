import Rule30.TransitStreamWall

/-!
The finite program is encoded in the incoming half-row. At each
four-tick boundary the two previous output cells select the next
operation. The unconsumed tape is restored in its prescribed code.
After the last instruction the recurring background supplies 11
forever, still using the two previous outputs as command bits.
-/
namespace Rule30.Transit.Stream.Code
open Ruler (frame)

def Loaded (x : Row) (p : Int) (w : Tape) := ∀ i : Nat, x (p-1-↑i)=w i

def input (w : Tape) (p : Int) : Row :=
  fun j => if j<p then w (p-1-j).toNat else false

theorem loaded (w : Tape) (p : Int) : Loaded (input w p) p w := by
  intro i
  rw [input,if_pos (by omega),show (p-1-(p-1-↑i)).toNat=i by omega]

variable {x : Row} {p : Int} {r c : Pair} {w : Tape}

theorem Loaded.all (h : Loaded x p w) : ∀ j<p, x j=input w p j := by
  intro j hj
  rw [input,if_pos hj,← h]
  congr 1
  omega

theorem Loaded.ready (h : Loaded x p (prepend r w)) :
    Ready x (p-7) 2 ∧ cells x (p-7)=r := by
  obtain ⟨b,d,m,g⟩ := data r w
  constructor
  · refine ⟨by decide,?_,?_⟩
    · rw [show p-7+2=p-1-↑(4:Nat) by omega,h,m]
    intro j lo hi
    unfold port at hi
    have u := h (p-1-j).toNat
    rw [show p-1-↑(p-1-j).toNat=j by omega,g _ (by omega)] at u
    exact u
  rw [cells,show p-7=p-1-↑(6:Nat) by omega,h,b,
    show p-1-↑(6:Nat)+1=p-1-↑(5:Nat) by omega,h,d]

theorem Loaded.consume (h : Loaded x p (prepend r w)) :
    Loaded (frame x 4) (p-7) w := by
  intro n
  have a := h.ready.1.shield (y:=input (prepend r w) p)
    (by rw [show port (p-7) 2=p by unfold port;omega];exact h.all)
  rw [show 4=2+2 by decide,a _ (by omega)]
  have b : ∀ i≤2*4, (window r w n).testBit i=input (prepend r w) p (p-↑n-↑i) := by
    intro i le
    rw [slide _ _ _ le]
    by_cases eq : n+i=0
    · rw [eq,zero,input,if_neg (by omega)]
    rw [input,if_pos (by omega),prepend,show (p-1-(p-↑n-↑i)).toNat+1=n+i by omega]
  have k := Carrier.evolve_sound (input (prepend r w) p) (p-↑n) _ 4 b
  rw [correct,Carrier.ray] at k
  rw [frame,show p-7-1-↑n+↑(2+2:Nat)=p-↑n-↑(4:Nat) by omega]
  exact k.symm

theorem Loaded.write (h : Loaded x p (prepend r w)) :
    cells (frame x 4) (p-7)=perform r (cells x p) := by
  have e := h.ready.1.even (by decide)
  rw [h.ready.2,show port (p-7) 2=p by unfold port;omega] at e
  exact e

def tape : List Pair → Tape
  | [] => base
  | r::rs => prepend r (tape rs)

theorem patch (rs : List Pair) (i : Nat) : tape rs (123*rs.length+i)=base i := by
  induction rs generalizing i with
  | nil => simp [tape]
  | cons r rs ih =>
    rw [List.length_cons,Nat.mul_succ,tape]
    exact fixed _ _ ih _ _

def state : List Pair → Pair → Nat → Pair
  | _, c, 0 => c
  | [], c, k+1 => state [] (perform (true,true) c) k
  | r::rs, c, k+1 => state rs (perform r c) k

/-- This invariant relates both the incoming half-row and the
active command at every step. It leaves the output history free. -/
theorem execute (rs : List Pair) (h : Loaded x p (tape rs)) (k : Nat) :
    Loaded (frame x (4*k)) (p-↑(7*k)) (tape (rs.drop k)) ∧
    cells (frame x (4*k)) (p-↑(7*k)) = state rs (cells x p) k := by
  induction k generalizing rs x p with
  | zero => simpa [Ruler.origin,state] using h
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm _ 4,Ruler.add,
      show p-↑(7*(k+1))=p-7-↑(7*k) by omega]
    cases rs with
    | nil =>
      have l : Loaded x p (prepend (true,true) (tape [])) := by simpa [tape,default] using h
      have u := ih [] l.consume
      rw [l.write] at u
      simpa [state] using u
    | cons r rs =>
      rw [tape] at h
      have u := ih rs h.consume
      rw [h.write] at u
      simpa [state] using u

end Rule30.Transit.Stream.Code
