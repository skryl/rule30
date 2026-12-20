import Rule30.TrackSpoolCopies

/-! Diagnostic single-site writes at the active gate. Each requested
bit regenerates on the next gate and stays readable forever in the
earlier positions of the log. This statement allows interventions,
and the constant-input case is proved to require none. -/
namespace Rule30.TrackSpool.Front
open Window
set_option Elab.async false

def pulse (z : Int) (n : Nat) (x : Row) (a : Bool) := setAt x (site z n n) a
def cycle (z : Int) (n : Nat) (x : Row) (a : Bool) := run (pulse z n x a) (hold n)
def log (z : Int) (seed : Bool) (bits : Nat → Bool) : Nat → Row
  | 0 => row z seed 0
  | n+1 => cycle z n (log z seed bits n) (bits n)

variable {x : Row} {z : Int} {i n : Nat} {b : Bool}

theorem reset (g : At x (edge z n) b) (a : Bool) :
    At (cycle z n x a) (edge z (n+1)) a := by
  let d := 2^(depth n+1)
  have h : 0<5*d := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have v := repeatGate (switched g.toContact a) (5*d) h
  rw [←latest,show 6*(5*d)=hold n by unfold d hold;omega,
    show edge z n-2*↑(5*d:Nat)=edge z (n+1) by unfold edge;rw [age,show 2^(40*age n+3)=d from rfl];omega] at v
  exact v

theorem writeEast (g : East x (base z n)) (a : Bool) : East (pulse z n x a) (base z n) := by
  intro i l
  rw [pulse,setAt,if_neg (by unfold site;omega),g _ l]

theorem moveEast (g : East x (base z n)) (a : Bool) :
    East (cycle z n x a) (base z (n+1)) := by
  have h := eastStep (writeEast g a) (hold n) (by unfold hold;omega)
  rw [show base z n+↑(hold n)=base z (n+1) by unfold base;rw [tick];omega] at h
  exact h

theorem newer (g : East x (base z n)) (a : Bool) :
    cycle z n x a (site z (n+1) n)=a := by
  have h := kept (writeEast g a) (Nat.le_refl n) 0 (by decide)
  simp only [Int.add_zero] at h
  rw [cycle,h,pulse,setAt,if_pos rfl]

theorem older (g : East x (base z n)) (a : Bool) (l : i<n) :
    cycle z n x a (site z (n+1) i)=x (site z n i) := by
  have h := kept (writeEast g a) (Nat.le_of_lt l) 0 (by decide)
  have q := spaced z n l
  simp only [Int.add_zero] at h
  rw [cycle,h,pulse,setAt,if_neg (by omega)]

theorem full (g : East x (base z n)) (h : At x (edge z n) b) (a : Bool) :
    cycle z n x a (site z (n+1) n)=a ∧
    cycle z n x a (site z (n+1) (n+1))=a ∧
    cycle z n x a (site z (n+1) (n+1)+3)=(!a) ∧
    ∀ i<n,cycle z n x a (site z (n+1) i)=x (site z n i) := by
  have p := contact (reset h a)
  exact ⟨newer g a,p.1,p.2,fun _ => older g a⟩

theorem running (z : Int) (b : Bool) (bits : Nat → Bool) (n : Nat) :
    East (log z b bits n) (base z n) ∧
    At (log z b bits n) (edge z n) (if n=0 then b else bits (n-1)) ∧
    ∀ i<n,log z b bits n (site z n i)=bits i := by
  induction n with
  | zero => exact ⟨east _ _ _,front _ _ _,by intro _ h;omega⟩
  | succ n ih =>
    rw [log,if_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel]
    refine ⟨moveEast ih.1 _,reset ih.2.1 _,?_⟩
    intro i l
    by_cases h : i=n
    · subst i;exact newer ih.1 _
    rw [older ih.1 _ (by omega),ih.2.2 i (by omega)]

theorem untouched (z : Int) (b : Bool) (n : Nat) :
    log z b (fun _ => b) n=row z b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : pulse z n (row z b n) b=row z b n := by
      funext j
      rw [pulse,setAt]
      split
      · rename_i h;rw [h,(copies z b (Nat.le_refl n)).1]
      rfl
    rw [log,ih,cycle,e,row,row,tick,run_add]

end Rule30.TrackSpool.Front
