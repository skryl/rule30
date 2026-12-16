import Rule30.QueueVetoWindowResult

/-! Compare two independent words, preserving a freely chosen
western continuation. Each position uses XOR, majority, XOR in
sequence. No preprocessing of the equality is required. -/
namespace Rule30.QueueVeto.Compare
open CyclicScan

abbrev Pairs := List (Bool × Bool)
def same : Pairs → Bool
  | [] => true
  | (a,b)::ps => (a==b) && same ps

def edge (n : Nat) : Int := 62*↑n+16
def last (n : Nat) := edge n-29*↑n

def block (j : Int) (a b : Bool) (y : Row) :=
  Duet.lay j a (Vote.lay (j-7) (a,!b) (Duet.lay (j-7-15) a y))

def prepare (j : Int) : Pairs → Row → Row
  | [],y => y
  | (a,b)::ps,y => block j a b (prepare (j-29) ps y)

theorem equal {u v : List Bool} (h : u.length=v.length) :
    same (u.zip v)=true ↔ u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [same]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp [same,ih h]

theorem reserveVote (j : Int) (p : Vote.Pins) (y : Row) :
    Vote.lay j p y (j-1)=false := by
  rw [Vote.lay,if_neg (by omega),show j-1-(j-32)=31 by omega]
  exact (Vote.pins p false).2.2.2.1

theorem prepare.reserve (j : Int) (ps : Pairs) (y : Row)
    (r : y (j-29*↑ps.length-1)=false) : prepare j ps y (j-1)=false := by
  cases ps with
  | nil => simpa [prepare] using r
  | cons p ps => exact Duet.low _ _ _

variable {x y : Row} {j : Int} {a b e : Bool} {ps : Pairs}

theorem pins (h : Vote.Ready x j (block j a b y) e) :
    x (j-9)=a ∧ x j=e ∧
    run x 9 (j-7-13)=a ∧ run x 9 (j-7-10)=(!b) ∧
    run x 9 (j-7)=(e ^^ a) ∧ run x 24 (j-7-15-9)=a := by
  unfold block at h
  have u := Duet.Entry.next h (reserveVote _ _ _)
  have q := u.read
  have v := u.step (Duet.high _ _ _)
  refine ⟨Duet.Entry.pin h,h.2.2,q.1,q.2.1,q.2.2,?_⟩
  rw [show 24=9+15 from rfl,run_add]
  exact Duet.Entry.pin v

theorem advance (h : Vote.Ready x j (block j a b y) e) (r : y (j-29-1)=false) :
    Vote.Ready (run x 33) (j-29) y (e && (a==b)) := by
  unfold block at h
  have u := Duet.Entry.next h (reserveVote _ _ _)
  have v := u.step (Duet.high _ _ _)
  have z := Duet.Entry.next v (by rw [show j-7-15-7=j-29 by omega];exact r)
  have g : (Vote.majority a (!b) (e ^^ a) ^^ a)=(e && (a==b)) := by
    cases a <;> cases b <;> cases e <;> rfl
  rw [g,show j-7-15-7=j-29 by omega,←run_add,←run_add] at z
  exact z

theorem through (h : Vote.Ready x j (prepare j ps y) e)
    (r : y (j-29*↑ps.length-1)=false) :
    Vote.Ready (run x (33*ps.length)) (j-29*↑ps.length) y (e && same ps) := by
  induction ps generalizing x j e with
  | nil => simpa [prepare,same,run] using h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    rw [List.length_cons,show j-29*↑(ps.length+1)-1=j-29-29*↑ps.length-1 by omega] at r
    rw [List.length_cons,show 33*(ps.length+1)=33+33*ps.length by omega,run_add,
      show j-29*↑(ps.length+1)=j-29-29*↑ps.length by omega,same,←Bool.and_assoc]
    rw [prepare] at h
    exact ih (advance h (prepare.reserve _ _ _ r)) r

end Rule30.QueueVeto.Compare
