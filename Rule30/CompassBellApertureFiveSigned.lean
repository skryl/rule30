import Rule30.CompassBellApertureFiveShield

/-!
Separated instructions. Each cell of the controller is a constant,
an input literal, or its complement. The time and displacement depend
only on the number of instructions.
-/
namespace Rule30.Watched.Control.Motion.Quint.Space

open Pulse.Five (issue)

def elapsed (n : Nat) := 216*(21^n-1)
def pads (n : Nat) := 8*(18*(21^n-1)+1)

def travel : Nat → Nat
  | 0 => 0
  | n+1 => travel n+12*pads n+1536

theorem lengthens (n : Nat) :
    elapsed (n+1)=elapsed n+30*pads n+4080 ∧
    8*elapsed n+21≤12*pads n := by
  have a : 0<21^n := Nat.pow_pos (by decide)
  unfold elapsed pads
  rw [Nat.pow_succ]
  omega

theorem geometry (n : Nat) : 5*travel n+480*n=2*elapsed n := by
  induction n with
  | zero => decide
  | succ n ih => rw [travel,(lengthens n).1];omega

def letter (a : Pulse.Five.Op) := script (spell a)
def schedule : List Pulse.Five.Op → Program
  | [] => []
  | a::as => schedule as ++ strip (pads as.length) ++ letter a

theorem lengths (as : List Pulse.Five.Op) :
    width (schedule as)=travel as.length ∧ time (schedule as)=elapsed as.length := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    let d := strip (pads as.length)
    obtain ⟨x,y,_⟩ := join (schedule as ++ d) (letter a) (fun _ => false) 0
    obtain ⟨j,k,_⟩ := join (schedule as) d (fun _ => false) 0
    rw [schedule,List.length_cons,x,y,j,k,ih.1,ih.2,travel,(lengthens _).1]
    unfold d letter
    rw [(size _).1,(size _).2,(block_size _).1,(block_size _).2]
    exact ⟨rfl,rfl⟩

theorem run_ok {x : Nat} {i : State} (h : Has x i) (as : List Pulse.Five.Op) :
    legal (schedule as) x=true ∧ Has (result (schedule as) x) (Pulse.Five.perm as i) := by
  induction as with
  | nil => exact ⟨rfl,h⟩
  | cons a as ih =>
    let d := strip (pads as.length)
    have e : legal d (result (schedule as) x)=true ∧
        Has (result d (result (schedule as) x)) (Pulse.Five.perm as i) :=
      rest ih.2 (18*(21^as.length-1)+1)
    have f := works e.2 (spell a)
    rw [table] at f
    obtain ⟨_,_,_,j,k⟩ := join (schedule as) d (fun _ => false) x
    obtain ⟨_,_,_,p,q⟩ := join (schedule as++d) (letter a) (fun _ => false) x
    rw [schedule,p,q,k,j,ih.1,e.1,letter,f.1]
    exact ⟨rfl,f.2⟩

variable {α : Type}

def Signed (f : (α → Bool) → Bool) :=
  (∃ b : Bool, ∀ v, f v=b) ∨ (∃ x : α, ∃ b : Bool, ∀ v, f v=(v x ^^ b))

theorem Signed.equal {f g : (α → Bool) → Bool} (h : Signed f)
    (e : ∀ v, f v=g v) : Signed g := funext e ▸ h

theorem lookup (op : Pulse.Five.Instruction α) (f : Pulse.Five.Op → Bool) :
    Signed (fun v => f (issue v op)) := by
  cases op with
  | a => exact .inl ⟨f none,fun _ => rfl⟩
  | b => exact .inl ⟨f (some false),fun _ => rfl⟩
  | c => exact .inl ⟨f (some true),fun _ => rfl⟩
  | test x =>
    cases p : f (some false) <;> cases q : f (some true)
    · exact .inl ⟨false,by intro v;dsimp only [issue];cases v x <;> assumption⟩
    · exact .inr ⟨x,false,by intro v;dsimp only [issue];cases v x <;> assumption⟩
    · exact .inr ⟨x,true,by intro v;dsimp only [issue];cases v x <;> assumption⟩
    exact .inl ⟨true,by intro v;dsimp only [issue];cases v x <;> assumption⟩

def install (as : Pulse.Five.Program α) (v : α → Bool) := schedule (as.map (issue v))

theorem shape (as : Pulse.Five.Program α) (v : α → Bool) :
    width (install as v)=travel as.length ∧ time (install as v)=elapsed as.length := by
  simpa only [install,List.length_map] using lengths (as.map (issue v))

theorem prepared (as : Pulse.Five.Program α) (v : α → Bool) :
    legal (install as v) (symbol 0)=true ∧
    Has (result (install as v) (symbol 0)) (Pulse.Five.execute v as 0) :=
  run_ok (initial_word 0) _

theorem controller (as : Pulse.Five.Program α) (p : Rail) (j : Nat) :
    Signed (fun v => compile (install as v) p j) := by
  induction as generalizing p with
  | nil => exact .inl ⟨p j,fun _ => rfl⟩
  | cons op as ih =>
    let d := pads as.length
    let m := install as
    let q := fun o => compile (letter o) p
    let r : α → Bool := fun _ => false
    have e (v : α → Bool) :
        compile (install (op::as) v) p j=compile (m v++strip d) (q (issue v op)) j := by
      rw [install,List.map_cons,schedule,List.length_map,
        (join _ (letter _) p 0).2.2.1]
      rfl
    by_cases h : j<travel as.length+12*d
    · refine (ih (compile (strip d) p)).equal ?_
      intro v
      rw [e]
      rw [←(join (install as v) (strip d) p 0).2.2.1]
      exact nearby (install as v) d p _ _ (by rw [(shape _ _).1];exact h)
    refine (lookup op (fun o => compile (m r++strip d) (q o) j)).equal ?_
    intro v
    rw [e]
    exact separate (prepared as r).1 (prepared as v).1
      (by rw [(shape _ _).1,(shape _ _).1]) (by rw [(shape _ _).2,(shape _ _).2])
      (by rw [(shape _ _).2];exact (lengthens as.length).2) _ _
      (by rw [(shape _ _).1];exact Nat.le_of_not_lt h)

end Rule30.Watched.Control.Motion.Quint.Space
