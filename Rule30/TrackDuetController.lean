import Rule30.TrackDuetPrefix

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)


structure Book where
  dates : Dates
  edge : Nat

def boot (u : Word) : Book := ⟨fun _ => scale*(body u+1),3*u.length⟩

def issue (P : CTS.Program) (s : Book) (k : Nat) (b : Bool) : Book :=
  let v := production P (3*k) b
  let gap := skip (3*k) b+2^s.edge*body v
  ⟨fun i => if i≤k then s.dates i else s.dates k+scale*gap,s.edge+3*v.length⟩

def sample (x : Row) (E : Nat) (s : Book) (k : Nat) :=
  read (replay x s.dates k) E (unit k) (s.dates k)

/-- The input is only needed at boot. The update reads no source configuration. -/
def controller (P : CTS.Program) (u : Word) (x : Row) (E : Nat) : Nat → Book
  | 0 => boot u
  | k+1 =>
    let s := controller P u x E k
    issue P s k (sample x E s k)

def pulse (P : CTS.Program) (u : Word) (x : Row) (E : Nat) (k : Nat) :=
  (controller P u x E k).dates k

def Matches (P : CTS.Program) (u : Word) (k : Nat) (s : Book) :=
  (∀i,i≤k → s.dates i=plan P u i) ∧ s.edge=limit (3*k) (line P u k)

variable {P : CTS.Program} {u : Word} (q : Ongoing P u) {x : Row} {E k : Nat} {s : Book}
    (g : Ready x (slot 0)) (l : Tail x E)

theorem first (P : CTS.Program) (u : Word) : Matches P u 0 (boot u) := by
  constructor
  · intro i e
    rw [show i=0 by omega,boot,plan,A,line,Queue.formula]
    simp [config] <;> rfl
  simp [boot,Queue.limit,line,config] <;> rfl

include q in
theorem issued (v : Matches P u k s) :
    Matches P u (k+1) (issue P s k (heads P u k)) := by
  constructor
  · intro i r
    by_cases y : i≤k
    · simpa only [issue,if_pos y] using v.1 i y
    have a : i=k+1 := by omega
    simp only [issue,if_neg (show ¬k+1≤k by omega),v.1 k (Nat.le_refl _),v.2,a,plan,TrackChorus.advance (q k),
      Nat.mul_add scale,TrackChorus.move]
  obtain ⟨b,t,e⟩ := List.exists_cons_of_ne_nil (q k)
  simp only [issue,v.2,heads,e,List.headD_cons,
    ForwardLoom.Spur.Walker.symbols _ _ _ b t e,Queue.limit,
    List.length_append,List.length_cons]
  omega

include q g l in
theorem exactSample (v : Matches P u k s) : sample x E s k=heads P u k := by
  rw [sample,v.1 k (Nat.le_refl _),←measured q g l k]
  have a := early q k
  apply onTime (by omega)
  intro t d
  have y := margin P u k
  unfold scale at y
  exact saved (schedule P u) v.1 x (by omega)

include q g l in
theorem accurate (k : Nat) : Matches P u k (controller P u x E k) := by
  induction k with
  | zero => exact first _ _
  | succ k ih =>
    rw [controller]
    simp only [exactSample q g l ih]
    exact issued q ih

include q g l in
theorem dates : pulse P u x E=plan P u :=
  funext (fun k => (accurate q g l k).1 k (Nat.le_refl _))

end Rule30.TrackDuet
