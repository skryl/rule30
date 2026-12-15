import Rule30.DoubleRelayRestoreBank

/-!
Intervene in one stored intermediate value, in physical time and space.
The second debit and restoration now run on the word with exactly
that binary digit toggled. Editing at tick three requires a live borrow.
-/
namespace Rule30.Two.SignedRelay.Restore
open Recurrent

def tick (i : Nat) (e : Cut) := 11*i+e.date
def site (i : Nat) (e : Cut) : Int := e.date-1-7*i
def changed (x : Row) (i : Nat) (e : Cut) := toggle (run x (tick i e)) (site i e)
def edited (x : Row) (i : Nat) (e : Cut) : Trace := fun t =>
  if t<tick i e then run x t else run (changed x i e) (t-tick i e)

theorem only (x : Row) (i : Nat) (e : Cut) (j : Int) :
    edited x i e (tick i e) j ≠ run x (tick i e) j ↔ j=site i e := by
  rw [edited,if_neg (by omega),Nat.sub_self,run,changed,toggle_one]

theorem Cut.bounds (e : Cut) : 2≤e.date ∧ e.date≤3 := by cases e <;> decide

theorem siteBound (i : Nat) (e : Cut) : -(tick i e:Int)≤site i e := by
  have := e.bounds
  unfold tick site
  omega

variable {x y : Row} {q : Bool} {a k i : Nat} {e : Cut}

private theorem cutAlignment (x : Row) (move : e.change=true) :
    cut x e=fun j => changed x 0 e (j-(18-e.date)) := by
  funext j
  unfold cut changed slice Ruler.frame view tick site
  rw [if_pos move,toggle,toggle,translate]
  simp only [Nat.mul_zero,Nat.zero_add]
  simp only [show j+(e.date:Int)-18=e.date-1-7*↑(0:Nat) ↔ j=17 by omega,
    show j-(18-(e.date:Int))=j+e.date-18 by omega]

private theorem resumed (x : Row) (move : e.change=true) {t : Nat} (h : e.date≤t) (j : Int) :
    resume x e t j=edited x 0 e t (j+t-18) := by
  rw [resume,cutAlignment x move,Ruler.frame,translate,edited,
    show tick 0 e=e.date by simp [tick],if_neg (by omega)]
  congr 1;omega

private theorem tailZero (x : Row) (move : e.change=true) :
    tail (edited x 0 e)=run (resume x e 11) := by
  have f : resume x e 11=fun j => run (changed x 0 e) (11-e.date) (j-7) := by
    funext j
    rw [resumed x move (by have := e.bounds;omega),edited,
      show tick 0 e=e.date by simp [tick],if_neg (by have := e.bounds;omega)]
    congr 1;omega
  funext t j
  rw [tail,edited,show tick 0 e=e.date by simp [tick],if_neg (by have := e.bounds;omega),
    f,translate,←run_add,show 11+t-e.date=11-e.date+t by have := e.bounds;omega]

private theorem nextEdit (x : Row) (i : Nat) (e : Cut) :
    changed (next x) i e=fun j => changed x (i+1) e (j-7) := by
  funext j
  unfold changed next site tick toggle
  rw [translate,←run_add,show 11+(11*i+e.date)=11*(i+1)+e.date by omega]
  split <;> split <;> first | rfl | omega

theorem tailStep (x : Row) (i : Nat) (e : Cut) :
    tail (edited x (i+1) e)=edited (next x) i e := by
  funext t j
  rw [tail,edited,edited,show tick (i+1) e=11+tick i e by unfold tick;omega]
  by_cases h : t<tick i e
  · rw [if_pos h,if_pos (by omega)]
    exact congrFun (congrFun (tailRun x) t) j
  rw [if_neg h,if_neg (by omega),nextEdit,translate,show 11+t-(11+tick i e)=t-tick i e by omega]

private theorem digitZero (a : Nat) :
    bit (a ^^^ 2^0)=(!bit a) ∧ (a ^^^ 2^0)/2=a/2 := by
  simp [bit,Nat.xor_div_two]

private theorem digitSucc (a i : Nat) :
    bit (a ^^^ 2^(i+1))=bit a ∧ (a ^^^ 2^(i+1))/2=(a/2 ^^^ 2^i) := by
  have p : 2^(i+1)%2=0 := by rw [Nat.pow_succ];simp
  constructor
  · simp [bit,p]
  rw [Nat.xor_div_two,Nat.pow_succ,Nat.mul_div_cancel _ (by decide)]

private theorem drop (h : e=.restored → q=true ∧ 2^(i+1) ∣ a) :
    e=.restored → borrow q (bit a)=true ∧ 2^i ∣ a/2 := by
  intro he
  obtain ⟨r,s⟩ := h he
  obtain ⟨u,b⟩ := s
  rw [Nat.pow_succ,show 2^i*2*u=2^i*u*2 by rw [Nat.mul_right_comm]] at b
  rw [b,r,Nat.mul_div_cancel _ (by decide)]
  exact ⟨by simp [borrow,bit],⟨u,rfl⟩⟩

/-- The first debit is always editable. On an incoming borrow,
the first restoration itself is also editable. The subsequent values
and full terminal packet agree with a single-bit change of the operand. -/
theorem Armed.modified (h : Armed x a k y q) (l : a<2^k) (j : i<k)
    (move : e.change=true) (ok : e=.restored → q=true ∧ 2^i ∣ a) :
    Done (edited x i e) (a ^^^ 2^i) k y q := by
  induction i generalizing k x a q with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨_,_,_,u,v,s⟩ := advance (e:=e) (d:=bit a) (y:=tape (a/2) k y)
        h.1 h.2 (fun he => (ok he).1)
      rw [Cut.effective,move,Bool.xor_true] at u v s
      have f : Armed (resume x e 11) (a/2) k y (borrow q (!bit a)) := s
      rw [Nat.pow_succ] at l
      have t := (f.run ((Nat.div_lt_iff_lt_mul (by decide)).mpr l)).2.2.2
      obtain ⟨g,r⟩ := digitZero a
      apply Done.extend
      · rw [tailZero x move,g,r];exact t
      · rw [g]
        rw [resumed x move (by have := e.bounds;omega)] at u
        exact u
      · rw [g]
        rw [resumed x move (by have := e.bounds;omega)] at v
        exact v
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨_,_,_,u,v,s⟩ := h.first
      rw [Nat.pow_succ] at l
      have f := ih s ((Nat.div_lt_iff_lt_mul (by decide)).mpr l) (by omega) (drop ok)
      obtain ⟨g,r⟩ := digitSucc a i
      apply Done.extend
      · rw [tailStep,g,r];exact f
      · rw [sample,edited,if_pos (by unfold tick;omega),g];exact u
      · rw [sample,edited,if_pos (by unfold tick;omega),g];exact v

end Rule30.Two.SignedRelay.Restore
