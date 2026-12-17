import Rule30.GridDelayGate

/-!
A row of simple read addresses for the entire word. After weighting
each trial by 106, one stored unit delays the pulse by exactly the
time of 51 pairs of turns. At a common date the index of the first
low cell in the bank is the entire generated word as a number.
Subsequent banks remain readable on the same ordinary orbit.
-/
namespace Rule30.Grid.DelayWord.Bank
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)

def pairs (m : Nat) : Script := List.replicate (2*m) none

theorem gap (m : Nat) (s : Bool) :
    value (pairs m) s=s ∧ score (pairs m) s=0 ∧
    trials (pairs m)=0 ∧ Scale.flips (pairs m)=2*m := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    have a : pairs (m+1)=none::none::pairs m := by
      unfold pairs
      rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    rw [a,value,value,update,update,Bool.not_not,score,score,points,update,update,
      Bool.not_not,trials,trials,Scale.flips,Scale.flips,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    exact ⟨rfl,rfl,rfl,by omega⟩

def rounds (n g : Nat) := 51*limit n+g
def before (x : Word) (m : Nat) := write true 106 x++pairs m
def tape (x : Word) (g : Nat) (u : Word) := before x (rounds x.length g)++ask 106 u

def row (x : Word) (g : Nat) (u : Word) : Row :=
  Balance.board (fun _ => false) (tape x g u) (106*limit u.length)

theorem summary (x : Word) (m : Nat) :
    value (before x m) false=false ∧ score (before x m) false=106*number x ∧
    trials (before x m)=106*limit x.length ∧
    Scale.flips (before x m)=2*x.length+2*m := by
  obtain ⟨v,p,t,f⟩ := gap m false
  obtain ⟨l,d⟩ := geometry true 106 x
  rw [before,value_add,restore,v,Balance.add,tally,if_pos rfl,restore,p,
    trials_add,flips_add,l,d,t,f,Nat.add_zero,Nat.add_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem alarm (x : Word) (g : Nat) (u : Word) :
    Scale.detector.eventually (row x g u) ↔ number x≠pack u := by
  obtain ⟨v,p,_⟩ := summary x (rounds x.length g)
  have a := (request 106 u).1
  rw [row,Balance.result,tape,Balance.add,v,p]
  omega

def launch (n m g : Nat) : Int :=
  208+24732*↑(106*limit n+106*limit m : Nat)+288*↑(2*n+2*rounds n g : Nat)

theorem origin (x : Word) (g : Nat) (u : Word) :
    Scale.start (tape x g u)=launch x.length u.length g := by
  have a := (Scale.layout (tape x g u) (106*limit u.length)).1
  obtain ⟨_,_,t,f⟩ := summary x (rounds x.length g)
  obtain ⟨r,s⟩ := (request 106 u).2
  rw [Scale.pin,tape,trials_add,flips_add,t,f,r,s] at a
  unfold launch tape
  omega

def date (n j : Nat) := 80163*(106*limit n)+1908*n+699+97308*limit n+1908*j
def index (n j i : Nat) := 51*(limit n-i)+j
def position (n m g j i : Nat) : Int :=
  launch n m g-↑(104895*(106*limit n)+2484*n+2484*index n j i : Nat)+↑(date n j)

private theorem split_at (x : Word) (g : Nat) (u : Word) (k : Nat)
    (h : k≤rounds x.length g) :
    ∃ z, tape x g u=before x k++z := by
  let m := rounds x.length g-k
  have p : pairs (rounds x.length g)=pairs k++pairs m := by
    unfold pairs m
    have z (i j : Nat) : (List.replicate i (none : Option Bool)) ++ List.replicate j none =
        List.replicate (i+j) none := by
      induction i with
      | zero => simp
      | succ i ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]
    rw [z,show 2*k+2*(rounds x.length g-k)=2*rounds x.length g by omega]
  exact ⟨pairs m++ask 106 u,by simp only [tape,before,p,List.append_assoc]⟩

theorem sample_cell (x : Word) (g : Nat) (u : Word) (j i : Nat)
    (r : j≤g) (h : i≤number x) :
    run (row x g u) (date x.length j) (position x.length u.length g j i)=true ↔
      i<number x := by
  let k := index x.length j i
  have a : k≤rounds x.length g := by unfold k index rounds;omega
  obtain ⟨z,b⟩ := split_at x g u k a
  have e := trace (k:=106*limit u.length) b
  obtain ⟨v,p,t,f⟩ := summary x k
  have d : spanOf (before x k)=104895*(106*limit x.length)+2484*x.length+2484*k := by
    rw [spanOf,t,f];omega
  have w := number_bound x
  have l : tickOf (before x k)=date x.length j+97308*(number x-i) := by
    rw [tickOf,v,t,f,p,show wait false=699 from rfl]
    unfold k index date
    omega
  rw [origin,d,l] at e
  unfold row position
  change frame _ (date x.length j) _=true ↔ _
  by_cases s : i=number x
  · rw [show date x.length j+97308*(number x-i)=date x.length j by omega] at e
    rw [e.2.2.1];simp [s]
  have q : date x.length j<date x.length j+97308*(number x-i) := by omega
  rw [e.1 _ q]
  have y := e.2.1
  unfold pair at y
  rw [show (17+phaseOf (before x k)+(date x.length j+97308*(number x-i)))%34=
    (17+phaseOf (before x k)+date x.length j)%34 by omega] at y
  exact iff_of_true y (by omega)

def FirstLow (x : Row) (n m g j i : Nat) :=
  (∀ r<i, x (position n m g j r)=true) ∧ x (position n m g j i)=false

/-- A spatial read of one row. No value on a prior row is needed. -/
theorem first_low (x : Word) (g : Nat) (u : Word) (j i : Nat) (r : j≤g) :
    FirstLow (run (row x g u) (date x.length j)) x.length u.length g j i ↔ i=number x := by
  have f : run (row x g u) (date x.length j)
      (position x.length u.length g j (number x))=false := by
    rw [←Bool.not_eq_true,sample_cell x g u j (number x) r (Nat.le_refl _)]
    omega
  constructor
  · intro p
    rcases Nat.lt_trichotomy i (number x) with a|a|a
    · have d := (sample_cell x g u j i r (Nat.le_of_lt a)).mpr a
      exact False.elim (Bool.false_ne_true (p.2.symm.trans d))
    · exact a
    exact False.elim (Bool.false_ne_true (f.symm.trans (p.1 _ a)))
  rintro rfl
  exact ⟨fun b h => (sample_cell x g u j b r (Nat.le_of_lt h)).mpr h,f⟩

end Rule30.Grid.DelayWord.Bank
