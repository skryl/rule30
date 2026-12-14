import Rule30.ForwardWindow

/-!
The first D+1 registers are adjacent 110-ray windows and independently
programmable. The last one launches a stream of fresh instructions on
a shared periodic tail. Its output supplies the first new pair. A new
register joins the simultaneous array on each subsequent visit.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

def rotate (u : Pair) : Pair := ⟨u.a ^^ u.b,u.a⟩

def stockProgram : Program := fun _ => rotate

def wallpaper := input stockProgram zero

def plan (first : Update) : Program := fun k => if k=0 then first else rotate

def panelAt (u : Pair) (f : Update) : Tape :=
  put (patch zero u) 40 (attach (compile f) dark)

def seed (D : Nat) (v : Nat → Pair) (f : Nat → Update) : Tape :=
  fun j => if j<110*D then panelAt (v (j/110)) (f (j/110)) (j%110)
    else input (plan (f D)) (v D) (j-110*D)

/-- The D+1 initial register windows are consecutive. All subsequent
addresses begin at the next sparse launch. -/
def start (D i : Nat) := if i<D then 110*i else base D (i-D)

def valueAt (D : Nat) (v : Nat → Pair) (f : Nat → Update) (i : Nat) :=
  if i<D then v i else eval (plan (f D)) (v D) (slot D (i-D))

def opcode (D : Nat) (f : Nat → Update) (i : Nat) :=
  if i≤D then f i else rotate

theorem rotate_code : (compile rotate).val=156 := by decide

theorem loop (s : Pair) : rotate (rotate (rotate s))=s := by
  rcases s with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem spacing (d : Nat) : ∃ l,2^(2*d)=1+3*l := by
  induction d with
  | zero => exact ⟨0,by decide⟩
  | succ d ih =>
    obtain ⟨l,e⟩ := ih
    refine ⟨4*l+1,?_⟩
    rw [Nat.mul_succ,Nat.pow_add,e]
    omega

variable (D : Nat)

theorem later_value (g : Update) (s : Pair) (k : Nat) :
    eval (plan g) s (k+2^cover D k)=plan g k (eval (plan g) s k) := by
  have a (j : Nat) (h : j>k) : plan g j=rotate := if_neg (by omega)
  have e (l : Nat) : eval (plan g) s (k+1+3*l)=plan g k (eval (plan g) s k) := by
    induction l with
    | zero => rw [Nat.mul_zero,Nat.add_zero,eval]
    | succ l ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,eval,eval,eval,a _ (by omega),
        a _ (by omega),a _ (by omega),loop,ih]
  obtain ⟨l,h⟩ := spacing (55*D+35*k+55)
  rw [show cover D k=2*(55*D+35*k+55) by unfold cover address;omega,h,← Nat.add_assoc]
  exact e l

theorem separate {i j : Nat} (h : i<j) : start D i+110≤start D j := by
  rw [start,start]
  split <;> split
  · omega
  · unfold base;omega
  · omega
  exact distinct D (by omega)

theorem fits {i n : Nat} (h : i≤D+n) : start D i+110≤span D n := by
  rw [start]
  split
  · unfold span cover;omega
  exact wider D (n:=i-D) (m:=n) (by omega)

theorem edge (n : Nat) : start D (D+n)=base D n := by
  rw [start,if_neg (by omega),Nat.add_sub_cancel_left]

theorem op (f : Nat → Update) (n : Nat) :
    opcode D f (D+n)=plan (f D) (slot D n) := by
  by_cases z : n=0
  · subst n;rw [opcode,if_pos (by omega)];rfl
  have q : slot D n≠0 := by
    have u := ordered D (show 0+1≤n by omega)
    have a := gap D 0
    omega
  rw [opcode,if_neg (by omega),plan,if_neg q]

variable (v : Nat → Pair) (f : Nat → Update)

theorem installed {i : Nat} (h : i≤D) :
    valueAt D v f i=v i ∧ opcode D f i=f i := by
  rw [valueAt,opcode,if_pos h]
  by_cases e : i<D
  · rw [if_pos e];exact ⟨rfl,rfl⟩
  rw [if_neg e,show i=D by omega,Nat.sub_self]
  exact ⟨rfl,rfl⟩

theorem generated (n : Nat) :
    valueAt D v f (D+n)=eval (plan (f D)) (v D) (slot D n) := by
  rw [valueAt,if_neg (by omega),Nat.add_sub_cancel_left]

theorem produced (n : Nat) :
    valueAt D v f (D+n+1)=opcode D f (D+n) (valueAt D v f (D+n)) := by
  rw [Nat.add_assoc,generated,generated,op,slot,later_value]

theorem initial :
    Entry (seed D v f) (110*D) (v D) (stream (plan (f D))) := by
  refine ⟨⟨zero,fun j h => ?_⟩,?_⟩
  · rw [seed,if_neg (by omega),Nat.add_sub_cancel_left,input,put,if_pos h]
  funext j
  rw [Loop.drop,seed,if_neg (by omega),show 110*D+40+j-110*D=40+j by omega]
  rw [input,put,if_neg (by omega),Nat.add_sub_cancel_left]

theorem launches (k : Nat) :
    Entry (passes (seed D v f) (6*k)) (110*D+address k)
      (eval (plan (f D)) (v D) k) (stream (shift (plan (f D)) k)) := by
  induction k with
  | zero =>
    rw [show shift (plan (f D)) 0=plan (f D) by funext j;rw [shift,Nat.zero_add]]
    exact initial D v f
  | succ k ih =>
    rw [shifted] at ih
    rw [step_at,← Nat.add_assoc,eval,Nat.mul_succ,passes_add,← action (plan (f D) k)]
    exact ih.transfer

theorem tile {i : Nat} (a : i<D) : Window (seed D v f) (110*i) (v i) (f i) := by
  have e (j : Nat) (h : j<110) : seed D v f (110*i+j)=panelAt (v i) (f i) j := by
    rw [seed,if_pos (by omega),show (110*i+j)/110=i by omega,
        show (110*i+j)%110=j by omega]
  refine ⟨⟨zero,fun j h => ?_⟩,dark,fun j h => ?_⟩
  · rw [e _ (by omega),panelAt,put,if_pos h]
  rw [Nat.add_assoc,e _ (by omega),panelAt,put,if_neg (by omega),Nat.add_sub_cancel_left]

theorem active {i n : Nat} (a : i≤D+n) :
    Window (frame D (seed D v f) n 0) (start D i) (valueAt D v f i) (opcode D f i) := by
  by_cases h : i<D
  · rw [start,if_pos h,(installed D v f (by omega : i≤D)).1,(installed D v f (by omega : i≤D)).2]
    apply (tile D v f h).copy
    intro k u
    have b : 110*i+k<span D 0 := by unfold span cover;omega
    rw [retained D _ (Nat.zero_le n) _ _ b,
      timed D _ _ _ _ (Nat.lt_of_lt_of_le b (wider D (by omega)))]
    rfl
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show D≤i by omega)
  subst i
  have b : j≤n := by omega
  rw [edge,generated,op]
  have e := launches D v f (slot D j)
  rw [shifted] at e
  apply (window_of_entry e).copy
  intro k u
  have w : 110*D+address (slot D j)+k<span D j := by unfold span cover;omega
  rw [retained D _ b _ _ w,timed D _ _ _ _ (Nat.lt_of_lt_of_le w (wider D (by omega)))]
  rfl

theorem tail_value {j : Nat} (a : 122≤j) :
    seed D v f (110*D+j)=wallpaper j := by
  rw [seed,if_neg (by omega),Nat.add_sub_cancel_left]
  exact identical_later _ _ zero 1 (fun k h => (if_neg (by omega : k≠0) :
    plan (f D) k=stockProgram k)) _ (by omega)

theorem fixed :
    ∃ b r,0<r ∧ b+r≤40+2^82 ∧ Repeats wallpaper b r ∧
    ∀ (D : Nat) (v : Nat → Pair) (f : Nat → Update),
    (∀ j>0,row (seed D v f) j=false) ∧
    (∀ j≥122,row (seed D v f) (-(↑(110*D+j):Int))=wallpaper j) := by
  obtain ⟨b,r,h,l,p⟩ := periodic stockProgram 1 (by decide) rfl
  refine ⟨40+b,r,h,by rw [Nat.mul_one] at l;omega,?_,?_⟩
  · intro i hi
    rw [wallpaper,input,put,put,if_neg (by omega),if_neg (by omega),
      show i+r-40=i-40+r by omega,p _ (by omega)]
  intro D v f
  refine ⟨blank _,?_⟩
  intro i a
  rw [row,if_neg (by omega),Int.neg_neg,show (↑(110*D+i):Int).toNat=110*D+i by omega,tail_value _ _ _ a]

end Rule30.Twin.Dual.Bank
