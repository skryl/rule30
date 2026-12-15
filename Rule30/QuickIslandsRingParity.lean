import Rule30.QuickIslandsRingLife
import Rule30.QuickIslandsRingReset

/-! Three operations per source bit. In phase one the delay
comes before the test. In phase zero it comes after the test. -/
namespace Rule30.Quick.Islands.Ring.Tag

def active (w : Tape) (i : Nat) := decide (w.length%3=0) && bit w i
def pre (w : Tape) (i : Nat) := active w i && decide (i%6=1)
def post (w : Tape) (i : Nat) := active w i && decide (i%6=0)

def group (w : Tape) (i : Nat) : Script :=
  [toggle (pre w i), inspect (active w i), toggle (post w i)]

def batch (w : Tape) : Nat → Script
  | 0 => []
  | i+1 => batch w i++group w i

def body (w : Tape) := batch w w.length

def parity (w : Tape) (i : Nat) :=
  decide (0<mass w ∧ (w.length+prefixSize w i)%6=3)

def operand (w : Tape) (i : Nat) := parity w i ^^ pre w i

theorem batch_length (w : Tape) (i : Nat) : (batch w i).length=3*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [batch,List.length_append,ih]
    simp [group];omega

theorem batch_prefix (w : Tape) (i j : Nat) (l : i≤j) :
    ∃ r : Script,batch w j=batch w i++r := by
  induction j with
  | zero => rw [show i=0 by omega]; exact ⟨[],rfl⟩
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨r,q⟩ := ih (by omega)
    exact ⟨r++group w j,by rw [batch,q,List.append_assoc]⟩

theorem group_at {w : Tape} {i : Nat} (l : i<w.length) :
    ∃ r : Script,body w=batch w i++(group w i++r) := by
  obtain ⟨r,q⟩ := batch_prefix w (i+1) w.length l
  rw [batch,List.append_assoc] at q
  exact ⟨r,q⟩

private theorem excluded {w : Tape} (a : w.length%3≠0) (i : Nat) :
    parity w i=false := by
  have := mod3 w i
  simp [parity,show (w.length+prefixSize w i)%6≠3 by omega]

variable {w : Tape} {i : Nat}

theorem update (l : i<w.length) :
    (operand w i ^^ post w i)=parity w (i+1) := by
  by_cases a : w.length%3=0
  · by_cases b : bit w i=true
    · have f := positive b
      have m := mod3 w i
      unfold operand
      simp only [pre,post,parity,sum l,active,a,b,f,true_and,decide_true,
        Bool.true_and,if_pos]
      unfold span
      by_cases c : i%6=0
      · simp [c];apply Bool.eq_iff_iff.mpr;simp;omega
      by_cases c' : i%6=1
      · simp [c'];apply Bool.eq_iff_iff.mpr;simp;omega
      simp [c,c',show ¬i%6≤1 by omega];omega
    simp [operand,pre,post,active,parity,sum l,b]
  simp [operand,pre,post,active,a,excluded a]

theorem branch (l : i<w.length) :
    active w i=true ∧ operand w i=true ↔ Later w i := by
  by_cases a : w.length%3=0
  · by_cases b : bit w i=true
    · have f := positive b
      have m := mod3 w i
      by_cases c : i%6=1
      · simp [Later,l,active,b,operand,pre,parity,f,a,c,lead];omega
      simp [Later,l,active,b,operand,pre,parity,f,a,c,lead]
    simp [active,Later,b]
  simp [active,Later,a]

theorem current (w : Tape) (i : Nat) (l : i≤w.length) :
    value (batch w i) (parity w 0)=parity w i := by
  have cat (p q : Script) (v : Bool) : value (p++q) v=value q (value p v) := by
    induction p generalizing v with
    | nil => rfl
    | cons a p ih => rw [List.cons_append,value,ih,value]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [batch,cat,ih (by omega),group]
    simp only [value,toggle_next,inspect_next]
    exact update l

theorem finish (w : Tape) : parity w w.length=true ↔ Steady w := by
  simp only [parity,endSize,decide_eq_true_eq,Steady,final]

end Rule30.Quick.Islands.Ring.Tag
