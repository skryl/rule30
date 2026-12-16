import Rule30.PentaFoldArc

/-! The local shift and the exact value of every bit from injection
to (and beyond) the intended contact. No scheduled read addresses
occur in relay. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
set_option Elab.async false

def inject (g : Arc) (z : Rail.Trace) (x : Row) (n : Int) : Bool :=
  let i := site (delay g) n
  if tap (delay g) n ∧ z i=some (g.line.phase,8) then x i else false

def relay (g : Arc) (z : Rail.Trace) (x w : Row) : Row :=
  fun n => w (n+1) || inject g z x (n+1)

def wire (g : Arc) (x : Film) : Film
  | 0 => fun _ => false
  | t+1 => relay g (Rail.cue g.line t) (x t) (wire g x t)

def Flying (g : Arc) (j t : Nat) (n : Int) :=
  g.line.send j<t ∧ ↑t+n=21*↑(target g j)

variable {g : Arc} (v : Valid g) (x : Film)
include v

theorem sends (t : Nat) (n : Int) :
    inject g (Rail.cue g.line t) (x t) n=true ↔
      ∃j,Rail.read g.line x j=true ∧ t=g.line.send j ∧ n=origin g (g.line.block j) := by
  simp only [inject,Rail.read]
  constructor
  · split
    · rename_i w
      obtain ⟨b,e⟩ := w
      obtain ⟨j,rfl,a⟩ := (Rail.sourceMark _ v.1 _ _).mp e
      rw [a]
      exact fun y => ⟨j,y,rfl,(entrance _ _ _).mp ⟨b,a⟩⟩
    simp
  rintro ⟨j,y,rfl,rfl⟩
  have a := start g j
  rw [if_pos ⟨((entrance _ _ _).mpr rfl).1,
    (Rail.sourceMark _ v.1 _ _).mpr ⟨j,rfl,a⟩⟩,a]
  exact y

theorem shifts (j t : Nat) (n : Int) :
    Flying g j (t+1) n ↔ Flying g j t (n+1) ∨
      t=g.line.send j ∧ n+1=origin g (g.line.block j) := by
  have := (duration v j).1
  unfold Flying;omega

theorem transported (t : Nat) (n : Int) :
    wire g x t n=true ↔ ∃j,Rail.read g.line x j=true ∧ Flying g j t n := by
  induction t generalizing n with
  | zero => simp [wire,Flying]
  | succ t ih =>
    simp only [wire,relay,Bool.or_eq_true,ih,sends v,shifts v]
    constructor
    · rintro (⟨j,b,u⟩|⟨j,b,u⟩)
      · exact ⟨j,b,Or.inl u⟩
      exact ⟨j,b,Or.inr u⟩
    rintro ⟨j,b,u|u⟩
    · exact Or.inl ⟨j,b,u⟩
    exact Or.inr ⟨j,b,u⟩

omit v in
theorem unique {j k : Nat} (e : target g j=target g k) : j=k := by
  unfold target at e
  by_cases a : j<k
  · have b := (g.line.train a).1;unfold Line.send at b;omega
  by_cases a : k<j
  · have b := (g.line.train a).1;unfold Line.send at b;omega
  omega

theorem literal {j t : Nat} {n : Int} (f : Flying g j t n) :
    wire g x t n=Rail.read g.line x j := by
  apply Bool.eq_iff_iff.mpr
  rw [transported v]
  constructor
  · rintro ⟨k,y,u⟩
    rwa [unique (g:=g) (show target g k=target g j by unfold Flying at f u;omega)] at y
  exact fun b => ⟨j,b,f⟩

theorem reaches (j : Nat) :
    wire g x (39*target g j) (endPin (target g j))=Rail.read g.line x j :=
  literal v x ⟨(duration v _).2,by unfold endPin;omega⟩

theorem sole (m : Nat) :
    wire g x (39*m) (endPin m)=true ↔
      ∃j,Rail.read g.line x j=true ∧ m=target g j := by
  rw [transported v]
  constructor
  · rintro ⟨j,b,u⟩
    exact ⟨j,b,by unfold Flying endPin at u;omega⟩
  rintro ⟨j,b,rfl⟩
  exact ⟨j,b,(duration v _).2,by unfold endPin;omega⟩

end Rule30.Penta.Slant.Difference.Input.Fold
