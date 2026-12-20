import Rule30.ComplexityResidues

/-!
In both reductions every cell of the initial row is a constant,
a single input literal, or (in the modulo-three layout) a second
copy of the same literal. Both exteriors are blank. The input
mask and output cell are independent of the data.
-/
namespace Rule30.Complexity
open RingScan
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field.Pair.Trio
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option Elab.async false

variable {a b : Tape} {d e : Bool} {i j k m n r : Nat} {z : Int}

def pin (i : Nat) : Int := -636*↑i-33
def twin (i : Nat) : Int := -636*↑i-245
def edge (n : Nat) : Int := -636*↑n-651

def clipped (x : Row) (n : Nat) : Row := fun p =>
  if edge n≤p ∧ p≤0 then x p else false

def board (d : Bool) (n : Nat) (a : Tape) :=
  clipped (Stream.install false (word d a n)) n

def template (n : Nat) := clipped (Stream.install false (fun _=>false)) n

theorem cut (x : Row) (n : Nat) (p : Int) (l : edge n≤p) (h : p≤0) :
    clipped x n p=x p := if_pos ⟨l,h⟩

theorem outside (d : Bool) (n : Nat) (a : Tape) (p : Int) (l : p<edge n ∨ 0<p) :
    board d n a p=false := if_neg (by omega)

theorem site (i : Nat) : Stream.site false (3*i)=pin i ∧
    Stream.site false (3*i+1)=twin i := by
  simp [Stream.site,Stream.port,width,pin,twin]
  omega

theorem primary (a : Tape) (d : Bool) (l : i<n) : board d n a (pin i)=a i := by
  rw [board,cut _ _ _ (by unfold edge pin;omega) (by unfold pin;omega),
    ←(site i).1,Stream.raw]
  simp [word,show 3*i/3=i by omega,show 3*i%3=0 by omega,l]

theorem secondary (a : Tape) (d : Bool) (l : i<n) : board d n a (twin i)=(d && a i) := by
  rw [board,cut _ _ _ (by unfold edge twin;omega) (by unfold twin;omega),
    ←(site i).2,Stream.raw]
  cases d <;> simp [word,show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega,l]

theorem edited (d : Bool) (a : Tape) (n : Nat) :
    word d a (n+1)=Stream.edit (Stream.edit (word d a n) (3*n) (a n)) (3*n+1) (d && a n) := by
  funext r
  by_cases h : r=3*n
  · subst r
    simp [word,Stream.edit,show 3*n/3=n by omega,show 3*n%3=0 by omega]
  by_cases u : r=3*n+1
  · subst r
    cases d <;> simp [word,Stream.edit,show (3*n+1)/3=n by omega,show (3*n+1)%3=1 by omega]
  rw [Stream.edit,if_neg u,Stream.edit,if_neg h,word,word]
  have v : (r/3<n+1 ∧ (r%3=0 ∨ d=true ∧ r%3=1)) ↔
      (r/3<n ∧ (r%3=0 ∨ d=true ∧ r%3=1)) := by
    constructor
    · rintro ⟨m,p⟩
      refine ⟨?_,p⟩
      rcases p with b|⟨_,b⟩ <;> omega
    · exact fun ⟨m,p⟩ => ⟨by omega,p⟩
  simp only [v]

theorem constants (a : Tape) (d : Bool)
    (l : ∀i<n,z≠pin i ∧ z≠twin i) : board d n a z=template n z := by
  have q : Stream.install false (word d a n) z=Stream.install false (fun _=>false) z := by
    induction n with
    | zero =>
      have q : word d a 0=fun _=>false := by funext i;simp [word]
      rw [q]
    | succ n ih =>
      have u := l n (by omega)
      rw [edited,Stream.separated,(site n).2,if_neg u.2,Stream.separated,(site n).1,
        if_neg u.1,ih (fun i e=>l i (by omega))]
  simp only [board,template,clipped,q]

theorem distinct (i j : Nat) :
    (pin i=pin j ↔ i=j) ∧ (twin i=twin j ↔ i=j) ∧ pin i≠twin j := by
  unfold pin twin
  omega

theorem predict (a : Tape) (d : Bool) (n : Nat) :
    run (board d n a) (time n) (position n)=decide (weight a n%modulus d≠0) := by
  refine Eq.trans ?_ (detect a d n)
  apply light_cone
  intro p l _
  by_cases h : 0<p
  · rw [outside d n a p (.inr h)]
    exact (RingScan.blank _ _ h).symm
  exact cut _ _ _ (by unfold edge;unfold position time at l;omega) (by omega)

theorem parity (a : Tape) (n : Nat) :
    run (board false n a) (432*n+430) (-204*↑n-221)=decide (weight a n%2=1) := by
  rw [←time,←position,predict]
  apply decide_eq_decide.mpr
  unfold modulus
  simp
  omega

theorem moduloThree (a : Tape) (n : Nat) :
    run (board true n a) (432*n+430) (-204*↑n-221)=decide (weight a n%3≠0) :=
  predict a true n

end Rule30.Complexity
