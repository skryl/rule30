import Rule30.GridWirePort

/-!
One fixed listener waits for its first consecutive highs. It uses
the following three bits without consulting the distance to the
packet. The last is the controlled write. This is a first-event
test and requires the start of the run.
-/
namespace Rule30.Grid.Wire.Peres
open Beat (load)
open Register (Four read)

def high (x : Row) (t : Nat) := run x t 1=true ∧ run x (t+1) 1=true
def called (x : Row) (t : Nat) := high x t ∧ ∀ u<t,¬high x u
def alarm (x : Row) := ∃ t,called x t ∧ run x (t+4) 1=true

theorem unique {x : Row} {t u : Nat} (h : called x t) (g : called x u) :
    t=u := by
  have a : ¬t<u := fun l => g.2 t l h.1
  have b : ¬u<t := fun l => h.2 u l g.1
  omega

theorem first_pair {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    called (load w) (index m) := by
  obtain ⟨d,f⟩ := Beat.first_double h.first
  have a : run (load w) (index m) 1=true := by
    rw [(Beat.front h.first _).2 _ (by omega),(Beat.cycle _).1,decide_eq_true_eq]
    unfold index
    omega
  refine ⟨⟨a,d.symm.trans a⟩,?_⟩
  rintro u l ⟨r,s⟩
  exact f u l (r.trans s.symm)

theorem written {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    let x := load w
    let k := index m
    called x k ∧ run x (k+2) 1=p.b ∧ run x (k+3) 1= !(p.b ^^ p.c) ∧
      run x (k+4) 1=(p.d ^^ (p.b && p.c)) ∧
      run x (k+4) 2=(p.b ^^ p.c) ∧ run x (k+4) 3=p.b := by
  obtain ⟨_,a,b,c⟩ := crossing h
  exact ⟨first_pair h,congrArg Four.a a,congrArg Four.b b,
    congrArg Four.c c,congrArg Four.b c,congrArg Four.a c⟩

theorem result {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    alarm (load w) ↔ (p.d ^^ (p.b && p.c))=true := by
  obtain ⟨a,_,_,b,_⟩ := written h
  constructor
  · rintro ⟨t,g,d⟩
    rw [unique g a,b] at d
    exact d
  exact fun e => ⟨_,a,b.trans e⟩

/-- An arbitrary amount of clear carrier may precede the two
independent input bits. The zero target gives an AND detector. -/
theorem conjunction (m : Nat) (b c : Bool) (w : Digits) :
    alarm (load (put m ⟨b,c,false⟩ w)) ↔ b=true ∧ c=true := by
  rw [result (literal m ⟨b,c,false⟩ w).1]
  simp

/-- A high target gives NAND without changing the listener. -/
theorem nand_gate (m : Nat) (b c : Bool) (w : Digits) :
    alarm (load (put m ⟨b,c,true⟩ w)) ↔ ¬(b=true ∧ c=true) := by
  rw [result (literal m ⟨b,c,true⟩ w).1]
  cases b <;> cases c <;> decide

/-- A blank carrier never calls the detector. -/
theorem no_call : ¬alarm (Beat.clock 0) := by
  rintro ⟨t,h,_⟩
  have q := h.1.1.trans h.1.2.symm
  rw [Beat.runs,Beat.runs] at q
  exact Beat.opposite t q

end Rule30.Grid.Wire.Peres
