import Rule30.WatchStore

/-!
Direct physical inputs for every instruction. The first test of a
one, including the final implicit test, gives the first report.
-/
namespace Rule30.Watched.Control.Store

def assemble (ops : List Instruction) := ops.flatMap packet

def train (ops : List Instruction) (cs : List Nat) := assemble ops ++ cs

def start (ops : List Instruction) (w : Nat) := input (train ops probe) w

theorem step_train (o : Instruction) (ops : List Instruction) (cs : List Nat) :
    train (o::ops) cs=packet o++train ops cs := by simp [train,assemble]

theorem duration (ops : List Instruction) (cs : List Nat) :
    (plan (train ops cs)).length=100*ops.length+(plan cs).length := by
  have d (o : Instruction) : (plan (packet o)).length=100 := by
    cases o with
    | nand b => cases b <;> decide +kernel
    | _ => decide +kernel
  induction ops with
  | nil => simp [train,assemble]
  | cons o ops ih =>
    have t : plan (packet o++train ops cs)=plan (packet o)++plan (train ops cs) := by
      simp [plan]
    rw [step_train,t,List.length_append,d,ih,List.length_cons]
    omega

private theorem local_pairs {p q : Rail} (n : Nat) (a : Pair) (h : ∀ i<n, p i=q i) :
    pairs p a n=pairs q a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pairs,pairs,h n (by omega),ih (by intro i hi;exact h i (by omega))]

theorem fixed_bits (u v : List Bool) (n : Nat) (h : n<u.length) :
    tape (u++v) n=tape u n := by
  induction u generalizing n with
  | nil => simp at h
  | cons c u ih =>
    rw [List.cons_append,tape,tape,shove,shove]
    exact congrArg Prod.fst (local_pairs n _ (by
      intro i hi
      exact ih _ (by simp at h;omega)))

theorem data (cs : List Nat) (w : Nat) (a : Bool) :
    input (packet (.nand a)++cs) w (-5)=a := by
  rw [input,launch,show (-5:Int)= -↑(5:Nat) by decide,left,plan,List.flatMap_append]
  cases a
  · change tape ([false,true,true,true,true,true]++_) 5=false
    rw [fixed_bits _ _ _ (by decide)];decide +kernel
  change tape ([false,true,true,true,false,true]++_) 5=true
  rw [fixed_bits _ _ _ (by decide)];decide +kernel

theorem stored (cs : List Nat) {w : Nat} {q : Bool} (h : Held w q) : input cs w 2=q :=
  (operand _ _ 0).trans h.value

theorem raw_gate (a : Bool) (cs : List Nat) {w : Nat} {q : Bool} (h : Held w q) :
    let s := input (packet (.nand a)++cs) w
    s (-5)=a ∧ s 2=q ∧ run s 100 2=(!(s 2 && s (-5))) := by
  obtain ⟨u,g⟩ := apply_instruction (.nand a) cs h rfl
  refine ⟨data _ _ _,stored _ h,?_⟩
  dsimp only
  rw [g.eq,stored _ u,stored _ h,data]
  rfl

def verdict : List Instruction → Bool → Option Nat
  | [],q => if q then some 0 else none
  | o::ops,q => if exit o q then some 0
    else (verdict ops (write o q)).map Nat.succ

theorem exact_time (ops : List Instruction) {w : Nat} {q : Bool} (h : Held w q) :
    match verdict ops q with
    | none => ¬ alarm.eventually (start ops w)
    | some i => First (start ops w) (100*i+1) := by
  induction ops generalizing w q with
  | nil =>
    cases q
    · exact skip h.value
    exact take h.value
  | cons o ops ih =>
    simp only [start,step_train,verdict]
    cases a : exit o q
    · obtain ⟨u,g⟩ := apply_instruction o (train ops probe) h a
      have y := ih u
      cases p : verdict ops (write o q) <;> rw [p] at y
      · exact mt g.eventual.mp y
      rename_i i
      change First _ (100*(i+1)+1)
      rw [show 100*(i+1)+1=100+(100*i+1) by omega]
      exact g.completes y
    exact report o _ h a

def values : List Instruction → Bool → Bool
  | [],q => q
  | o::ops,q => values ops (write o q)

def memory : List Instruction → Nat → Nat
  | [],w => w
  | o::ops,w => memory ops (update o w)

def runs : List Instruction → Bool → Prop
  | [],_ => True
  | o::ops,q => exit o q=false ∧ runs ops (write o q)

/-- All unused commands remain encoded on the same orbit. -/
theorem continuation (ops : List Instruction) (cs : List Nat)
    {w : Nat} {q : Bool} (h : Held w q) (r : runs ops q) :
    Held (memory ops w) (values ops q) ∧
    Gap (input (train ops cs) w) (100*ops.length) (input cs (memory ops w)) := by
  induction ops generalizing w q with
  | nil => exact ⟨h,Gap.refl _⟩
  | cons o ops ih =>
    rw [runs] at r
    obtain ⟨a,b⟩ := apply_instruction o (train ops cs) h r.1
    obtain ⟨c,d⟩ := ih a r.2
    rw [step_train,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact ⟨c,b.trans d⟩

theorem fixed_left (ops : List Instruction) (w i : Nat) (hi : 1550*ops.length+930≤i) :
    start ops w (-↑i)=ground 0 i := by
  let c := train ops probe
  have d : (plan c).length=100*ops.length+60 := duration _ _
  have hw : span (plan c)=155*(10*ops.length+6) := by rw [span,d];omega
  have f := fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  change input c w _=_
  rw [input,launch,left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Store
