import Rule30.ForwardLoomForgeResult

/-! Source accounting for tapes with no first-pass reserved write.
Each occupied record is two commands. Vacant records cost no command.
The second pass always exists. Later full passes recur for even n. -/
namespace Rule30.ForwardLoom.Forge.Drive

def odd (n : Nat) := decide (n%2=1)
def pile (a : Bool) (w : Word) := w.flatMap (issue a)
def lap (w : Word) (j : Nat) := w.length+j*(pile false w).length
def depth (w : Word) (j i : Nat) := lap w j + (pile false (w.take i)).length
def Admitted (w : Word) (j : Nat) := j=0 ∨ w.length%2=0

variable (a : Bool) (w v : Word) (k : Nat)

theorem pile_append : pile a (w++v)=pile a w++pile a v := by
  simp [pile]

theorem pile_cons (b : Bool) : pile a (b::w)=issue a b++pile a w := by
  simp [pile]

theorem pile_even : (pile a w).length%2=0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pile_cons,List.length_append]
    cases b <;> simp only [issue,if_false,if_true,Bool.false_eq_true,
      List.length_nil,List.length_cons] <;> omega

theorem rewrite : jobs k (pile false w)=pile (odd k) w := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    rw [pile_cons,pile_cons]
    cases b
    · exact ih k
    change jobs k (false::true::pile false w)=odd k::true::pile (odd k) w
    rw [jobs,jobs,ih,show odd (k+1+1)=odd k by simp [odd];omega,
      show slot (k+1)=odd k by simp [slot,odd];omega]
    rfl

variable {w : Word} {i j : Nat}

theorem generated (q : Unmarked w) : jobs 0 w=pile false w := by
  suffices h : ∀m≤w.length,jobs 0 (w.take m)=pile false (w.take m) by
    simpa using h w.length (by omega)
  intro m u
  induction m with
  | zero => rfl
  | succ m ih =>
    have l : m<w.length := u
    rw [List.take_succ_eq_append_getElem l,jobs_append,pile_append,ih (by omega),
      List.length_take,Nat.min_eq_left (by omega),Nat.zero_add,jobs,jobs,List.append_nil]
    cases e : w[m]
    · rfl
    have z := q m ((List.getElem?_eq_getElem l).trans (by rw [e]))
    rw [show slot m=false by simp [slot,z]]
    rfl

theorem parity : odd (lap w j)=odd w.length := by
  unfold odd lap
  rw [Nat.add_mod,Nat.mul_mod,pile_even]
  simp

theorem start_lap (q : Unmarked w) (h : Admitted w j) :
    epoch w (lap w j)=stage (lap w j) (pile false w) := by
  induction j with
  | zero => simp [lap,done,generated q]
  | succ j ih =>
    have e : w.length%2=0 := h.resolve_left (by omega)
    have u : lap w (j+1)=lap w j+(pile false w).length := by
      simp [lap,Nat.add_mul,Nat.add_assoc]
    have z := pass (lap w j) (pile false w) []
    rw [List.append_nil,List.nil_append,rewrite,parity,show odd w.length=false by simp [odd,e]] at z
    rw [u,epoch,add]
    rw [epoch] at ih
    rw [ih (.inr e)]
    exact z

theorem rotation (q : Unmarked w) (h : Admitted w j) (i : Nat) :
    epoch w (depth w j i)=stage (depth w j i)
      (pile false (w.drop i) ++ pile (odd w.length) (w.take i)) := by
  have e := start_lap q h
  rw [epoch,←List.take_append_drop i w] at e
  rw [pile_append,List.take_append_drop] at e
  rw [depth,epoch,add,e,pass,rewrite,parity]

theorem depth_succ (l : i<w.length) :
    depth w j (i+1)=depth w j i + if w[i] then 2 else 0 := by
  unfold depth
  rw [List.take_succ_eq_append_getElem l,pile_append,List.length_append,Nat.add_assoc]
  cases w[i] <;> rfl

theorem depth_parity : odd (depth w j i)=odd w.length := by
  rw [←parity (w:=w) (j:=j)]
  unfold odd depth
  rw [Nat.add_mod,pile_even]
  simp

theorem pairCommands (q : Unmarked w) (h : Admitted w j) (g : w[i]?=some true) :
    let d := depth w j i
    let u := pile false (w.drop (i+1)) ++ pile (odd w.length) (w.take i)
    (epoch w d).tape=false::true::u ∧ emitted (epoch w d)=[] ∧
      (epoch w (d+1)).tape=true::u ∧ emitted (epoch w (d+1))=[odd w.length,true] ∧
      (epoch w (d+2)).tape=u++[odd w.length,true] := by
  obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp g
  dsimp only
  have r := rotation q h i
  rw [List.drop_eq_getElem_cons l,eq,pile_cons] at r
  simp only [issue,if_true,List.cons_append,List.nil_append] at r
  have advance (d : Nat) : epoch w (d+1)=CTS.next (epoch w d) := by
    rw [epoch,add];rfl
  have z := depth_parity (w:=w) (j:=j) (i:=i)
  have a : slot (depth w j i+1)=odd w.length := by
    rw [←z]
    simp [slot,odd]
    omega
  rw [advance (depth w j i+1),advance,r,emittedAt,command]
  simp only [issue,Bool.false_eq_true,if_false,List.append_nil]
  rw [emittedAt,command,a]
  simp [stage,issue]

end Rule30.ForwardLoom.Forge.Drive
