import Rule30.CompassQueueFlareMillSocketClock

/-!
The bare two-sided periodic row serves every delay and placement.
Its encoding has just three data cells. Position two holds the
complement of the right operand. The left operand goes immediately
before or after it according to the length of the source queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
open Two (endpoints ends)

set_option Elab.async false

def bare : Row := fun j => bit (38+j)
def west : Period where
  bits := List.ofFn fun i : Fin 143 => bit (61-↑i.val)
  positive := by rw [List.length_ofFn];decide
def east : Period where
  bits := List.ofFn fun i : Fin 143 => bit (65+↑i.val)
  positive := by rw [List.length_ofFn];decide

def gap (w : Word) := (w.length-19)/5
def input (k : Nat) (w : Word) := load bare k (choose (gap w)) (Gate.left w) (Gate.right w)
def code (k : Nat) : Encoding where
  left := west
  right := east
  start _ := base k+15
  data w := List.ofFn fun i : Fin 3 => input k w (base k+15+↑i.val)

def received (k r : Nat) (z a b c : Bool) :=
  splice (trace bare 2) (column (run bare (11*r)) k z a b c) (11*r)

variable {x : Row} {k n m r t D : Nat} {z a b c : Bool} {f g : Nat → Bool}

theorem orbit (t : Nat) (j : Int) : run bare t j=bit (38+j+39*↑t) := by
  induction t generalizing j with
  | zero => simp [run,bare]
  | succ t ih =>
    rw [run,Rule30.step,ih,ih,ih,
      show 38+(j-1)+39*↑t=38+j+39*↑t-1 by omega,
      show 38+(j+1)+39*↑t=38+j+39*↑t+1 by omega,tick]
    congr 1;omega

theorem ready (k : Nat) : Ready bare k := fun t i _ => orbit t i
theorem neutral (t : Nat) : trace bare 2 t=clock t := orbit t 2

theorem returns (r : Nat) : run bare (11*r)=bare := by
  funext j
  rw [orbit,bare]
  exact same (by omega)

theorem extent (k : Nat) (w : Word) :
    (code k).left.bits.length=143 ∧ (code k).right.bits.length=143 ∧
    (code k).start w=24+286*↑k ∧ ((code k).data w).length=3 := by
  simp only [code,east,west,List.length_ofFn]
  exact ⟨trivial,trivial,by unfold base;omega,trivial⟩

theorem encoded (k : Nat) (w : Word) : (code k).row w=input k w := by
  funext j
  rw [Encoding.row]
  dsimp only [code]
  have o : 15≤off (choose (gap w)) ∧ off (choose (gap w))≤17 := by unfold off;split <;> decide
  split
  · simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      input,load,if_neg (show j≠lhs k (choose (gap w)) by unfold lhs;omega),
      if_neg (show j≠rhs k by unfold rhs;omega),bare]
    exact same (by unfold base at *;omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k+15+↑(j-(base k+15)).toNat=j by omega]
  rename_i e
  rw [List.length_ofFn] at e
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    input,load,if_neg (show j≠lhs k (choose (gap w)) by unfold lhs;omega),
    if_neg (show j≠rhs k by unfold rhs;omega),bare]
  exact same (by unfold base at *;omega)

theorem identified (k m : Nat) (a b : Bool) :
    (code k).row (endpoints m a b)=load bare k (choose m) a b := by
  have l : gap (endpoints m a b)=m := by
    simp only [gap,endpoints,List.length_append,List.length_cons,
      show suffix.length=4 from rfl,copiesLength]
    omega
  rw [encoded,input,l,(Gate.taps m a b).1,(Gate.taps m a b).2]

theorem literal (k m : Nat) (a b : Bool) :
    let w := endpoints m a b
    let x := (code k).row w
    x (lhs k (choose m))=(!a) ∧ x (rhs k)=(!b) ∧
    (code k).row (endpoints m (!a) b)=Copy.flip x (lhs k (choose m)) ∧
    (code k).row (endpoints m a (!b))=Copy.flip x (rhs k) := by
  dsimp only
  rw [identified,identified,identified]
  have e : rhs k≠lhs k (choose m) := by unfold lhs rhs off;split <;> omega
  exact ⟨by simp [load],by simp [load,e],independent ..⟩

theorem Hit.later (s : Hit f D) (q : Quiet g) (r : Nat) :
    Hit (splice g f (11*r)) (11*r+D) := by
  obtain ⟨u,v,w,p,y⟩ := s
  refine ⟨?_,?_,?_,by omega,?_⟩
  · intro t l
    rw [splice];split
    · exact q t
    rw [u _ (by omega),←cycle _ r,Nat.add_sub_of_le (by omega)]
  · rw [splice,if_neg (by omega),Nat.add_sub_cancel_left,v]
  · rw [cycle,w]
  rw [show 11*r+D-1=11*r+(D-1) by omega,cycle,y]

theorem Quiet.later (s : Quiet f) (q : Quiet g) (r : Nat) : Quiet (splice g f (11*r)) := by
  intro t
  rw [splice];split
  · exact q t
  rw [s _,←cycle _ r,Nat.add_sub_of_le (by omega)]

theorem delayed (k r : Nat) (z a b c : Bool) :
    let f := received k r z a b c
    (output z a b c=true → Hit f (11*r+deadline k)) ∧
    (output z a b c=false → Quiet f) := by
  dsimp only [received]
  rw [returns]
  exact ⟨fun e => ((ready k).opened.alarm e).later neutral r,
    fun e => ((ready k).silent e).later neutral r⟩

theorem detect (k r : Nat) (z a b c : Bool) :
    (∃ t,double (received k r z a b c) t) ↔ output z a b c=true := by
  refine ⟨fun ⟨t,u⟩ => ?_,fun e => ⟨_,((delayed k r z a b c).1 e).first.1⟩⟩
  cases e : output z a b c
  · exact False.elim (((delayed k r z a b c).2 e).absent _ u)
  rfl

theorem direct (x : Row) (k : Nat) (z a b : Bool) :
    column x k z a b false=trace (load x k z a b) 2 := by
  funext t
  rw [column,splice]
  split
  · rfl
  rw [trace,branch,change,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)];rfl

theorem plain (k : Nat) (z a b : Bool) :
    received k 0 z a b false=trace (load bare k z a b) 2 := by
  funext t
  simp only [received,direct,splice,Nat.mul_zero,run,Nat.not_lt_zero,if_false,Nat.sub_zero]

theorem correct (k m : Nat) (a b : Bool) :
    let w := endpoints m a b
    let x := (code k).row w
    ((∃ t,double (trace x 2) t) ↔ ends w) ∧
    (ends w → First (double (trace x 2)) (deadline k)) ∧
    (¬ends w → Quiet (trace x 2)) := by
  dsimp only
  rw [identified,←plain,detect,language]
  have d := delayed k 0 (choose m) a b false
  simp only [output,Bool.xor_false,Nat.mul_zero,Nat.zero_add] at d ⊢
  exact ⟨trivial,fun e => (d.1 e).first,fun e => d.2 (by simpa using e)⟩

theorem causal (k m r : Nat) (a b : Bool) :
    let w := endpoints m a b
    let z := choose m
    let x := load (run bare (11*r)) k z a b
    let f := received k r z a b false
    let g := received k r z a b true
    x=(code k).row w ∧
    run x 15 (pinAt k)=(!test z a b) ∧
    branch (run bare (11*r)) k z a b true=Copy.flip (run x 15) (pinAt k) ∧
    ((∃ t,double f t) ↔ ends w) ∧ ((∃ t,double g t) ↔ ¬ends w) ∧
    (ends w → First (double f) (11*r+deadline k) ∧ Quiet g) ∧
    (¬ends w → Quiet f ∧ First (double g) (11*r+deadline k)) := by
  dsimp only
  rw [returns,identified,detect,detect,language]
  have u := delayed k r (choose m) a b false
  have v := delayed k r (choose m) a b true
  simp only [output,Bool.xor_false,Bool.xor_true,Bool.not_eq_true',Bool.not_eq_false'] at u v ⊢
  exact ⟨trivial,(ready k).opened.raw ..,rfl,trivial,by simp,
    fun e => ⟨(u.1 e).first,v.2 e⟩,
    fun e => ⟨u.2 (by simpa using e),(v.1 (by simpa using e)).first⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
