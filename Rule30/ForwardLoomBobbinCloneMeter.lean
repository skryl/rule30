import Rule30.ForwardLoomBobbinCloneCheck

/-! Each certified alphabet carries positive integral weights. Its
output weight is always strictly below twice the input or always
strictly between twice and three times the input. Either inequality
excludes any integral replication factor greater than one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below rep)
set_option Elab.async false

variable {m : Meter} {s w x y : Tape} {v : Node}

theorem mass.append (m : Meter) (x y : Tape) : mass m (x++y)=mass m x+mass m y := by
  induction x with
  | nil => rw [List.nil_append,mass,Nat.zero_add]
  | cons r x ih => rw [List.cons_append,mass,mass,ih,Nat.add_assoc]

theorem mass.copies (m : Meter) (x : Tape) (k : Nat) :
    mass m (rep x k)=k*mass m x := by
  induction k with
  | zero => rw [rep,mass,Nat.zero_mul]
  | succ k ih => rw [rep.back,mass.append,ih,Nat.succ_mul]

theorem letter (h : certificate m s=true) (r : Digit) (e : 0<fee m r) :
    act [r] s=s ∧ enabled m (below [r] s)=true ∧
      rate m (fee m r) (mass m (below [r] s))=true := by
  have d : ∀q : Digit,q ∈ ([0,1,2,3,4] : Tape) := by decide
  have a := List.all_eq_true.mp h r (d r)
  simp only [if_neg (Nat.ne_of_gt e),arc_eq,Bool.and_eq_true,beq_iff_eq] at a
  exact ⟨a.1.1,a.1.2,a.2⟩

theorem Ready.nil (s : Tape) : Ready (s,[]) :=
  ⟨⟨false,0,0,0,0⟩,rfl,rfl⟩

theorem Ready.more (h : Ready v) : Ready (step v) := by
  rcases v with ⟨p,_|⟨r,u⟩⟩
  · exact h
  obtain ⟨m,g,e⟩ := h
  change enabled m (r::u)=true at e
  rw [enabled,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨f,z,_⟩ := letter g r e.1
  change act [r] p=p at f
  rw [step_eq,f]
  refine ⟨m,g,?_⟩
  change enabled m (u++below [r] p)=true
  rw [enabled,List.all_append,Bool.and_eq_true]
  exact ⟨e.2,z⟩

theorem Ready.persists (h : Ready v) (n : Nat) : Ready (run v n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.more

theorem rate.add {a b c d : Nat} (h : rate m a b=true) (k : rate m c d=true) :
    rate m (a+c) (b+d)=true := by
  cases t : m.fast <;> simp [rate,t] at h k ⊢ <;> omega

theorem rate.total (h : certificate m s=true) (e : enabled m w=true) (l : w≠[]) :
    rate m (mass m w) (mass m (below w s))=true := by
  induction w with
  | nil => contradiction
  | cons r w ih =>
    rw [enabled,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨a,_,b⟩ := letter h r e.1
    by_cases k : w=[]
    · rw [k,mass,mass,Nat.add_zero];exact b
    rw [mass,show r::w=[r]++w from rfl,below.product,a,mass.append]
    exact rate.add b (ih e.2 k)

theorem Ready.blocks (h : Ready (s,w)) (l : w≠[]) (k : Nat) :
    below w s≠rep w (k+2) := by
  intro e
  obtain ⟨m,g,j⟩ := h
  have a := rate.total g j l
  change rate m (mass m w) (mass m (below w s))=true at a
  rw [e,mass.copies] at a
  cases k <;> cases t : m.fast <;> simp [rate,t,Nat.succ_mul] at a <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
