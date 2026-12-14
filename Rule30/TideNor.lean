import Rule30.TideGrowth
import Rule30.TideLoad
import Rule30.TideImage

/-!
A literal NOR decides whether the memory boundary skips a record.
Visits with a high result recur within 172 ticks. Any two operands
and any finite remaining payload can be placed at a visit of any
prescribed age by effective preparation of the initial row.
-/
namespace Rule30.Tide
open Rating (High enabled score)

def nor (a b : Bool) := !(a || b)

variable {t : Nat} {x : Row} {i j : Int}

theorem selected (h : enabled (phase t i)=true) :
    substrate t (i-1)=true ∧ substrate t i=false ∧ substrate t (i+1)=true := by
  simp only [substrate,back,forth,reduced]
  simpa only [enabled,Bool.and_eq_true,Bool.not_eq_true',and_assoc] using h

theorem Cut.norGate (c : Cut x t i) (h : enabled (phase t i)=true) :
    step x (i+1)=nor (x (i+1)) (x (i+2)) ∧
    (short x t i=true ↔ step x (i+1)=true) := by
  obtain ⟨l,a,b⟩ := selected h
  have p : x i=true := by rw [c.first,a]; rfl
  constructor
  · rw [step,show i+1-1=i by omega,p,show i+1+1=i+2 by omega]
    simp [nor,localRule]
  simp only [short,←shift t,step,show i-1+1=i by omega,show i+1-1=i by omega,
    c.before (i-1) (by omega),c.before (i-1-1) (by omega),p,l,a,b]
  simp [localRule]

theorem Cut.advance (c : Cut x t i) (h : enabled (phase t i)=true)
    (g : Cut (step x) (t+1) j) :
    i+1≤j ∧ (j=i+1 ↔ nor (x (i+1)) (x (i+2))=false) := by
  obtain ⟨l,a,b⟩ := selected h
  have p : x i=true := by rw [c.first,a];rfl
  have q := c.speed g
  have d := g.different
  have m : j≠i-1 := by
    intro u
    apply d
    rw [u,←shift,step,step,show i-1+1=i by omega,c.before _ (by omega),
      c.before _ (by omega),p,l,a]
    rfl
  have n : j≠i := by
    intro u
    apply d
    rw [u,←shift,step,step,c.before _ (by omega),p,l,a,b]
    rfl
  refine ⟨by omega,?_⟩
  have f := (c.shortened g).symm.trans (c.norGate h).2
  rw [(c.norGate h).1] at f
  cases v : nor (x (i+1)) (x (i+2)) <;> simp [v] at f ⊢ <;> omega

namespace Board

variable (s : Board) (t : Nat)

def active := enabled (phase t (s.pos t))
def pulse := High (run s.x t) t (s.pos t)
def result := run s.x (t+1) (s.pos t+1)

theorem gate (h : s.active t=true) :
    s.result t=nor (run s.x t (s.pos t+1)) (run s.x t (s.pos t+2)) ∧
    (s.result t=true ↔ s.width (t+1)<s.width t) ∧
    (s.result t=false ↔ s.pos (t+1)=s.pos t+1) := by
  obtain ⟨r,a⟩ := (s.cut t).norGate h
  refine ⟨r,a.symm.trans (s.shorter t),?_⟩
  rw [((s.cut t).advance h (s.cut (t+1))).2,result,run,r]

theorem high (h : s.pulse t) :
    s.active t=true ∧ s.result t=true ∧ s.width (t+1)<s.width t := by
  have g := s.gate t h.1
  have r : s.result t=true := by rw [g.1,h.2.1,h.2.2];rfl
  exact ⟨h.1,r,g.2.1.mp r⟩

theorem recurring : ∃ u, t≤u ∧ u≤t+171 ∧ s.pulse u := by
  suffices ∀ n, score (run s.x t) t (s.pos t)≤n → ∃ u, t≤u ∧ u≤t+n ∧ s.pulse u from
    this 171 (Rating.bound _ _ _)
  intro n
  induction n generalizing t with
  | zero =>
    intro a
    by_cases h : s.pulse t
    · exact ⟨t,by omega,by omega,h⟩
    have f := Rating.lower (s.cut t) (s.cut (t+1)) h
    omega
  | succ n ih =>
    intro a
    by_cases h : s.pulse t
    · exact ⟨t,by omega,by omega,h⟩
    have f : score (run s.x (t+1)) (t+1) (s.pos (t+1)) <
        score (run s.x t) t (s.pos t) := Rating.lower (s.cut t) (s.cut (t+1)) h
    obtain ⟨u,l,b,c⟩ := ih (t+1) (by omega)
    exact ⟨u,by omega,by omega,c⟩

theorem deep (n : Nat) : ∃ T, ∀ t≥T, ∃ u, t≤u ∧ u≤t+171 ∧
    s.pulse u ∧ ↑n<s.width u ∧ ↑n<s.width (u+1) := by
  obtain ⟨T,h⟩ := s.diverges n
  refine ⟨T,?_⟩
  intro t ht
  obtain ⟨u,a,b,c⟩ := s.recurring t
  exact ⟨u,a,b,c,h u (by omega),h _ (by omega)⟩

def station (t : Nat) : Int := 5+21*(↑t+1)+17*↑(t/2)

theorem selectedStation : enabled (phase t (station t))=true := by
  have p : phase t (station t)=7 ∨ phase t (station t)=8 := by
    unfold phase station
    rw [show 10*(5+21*((↑t:Int)+1)+17*↑(t/2))-↑t=
      (8-↑(t%2))+42*(6+5*↑t+4*↑(t/2)) by omega,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rcases p with d|d <;> rw [d] <;> decide +kernel

def arrange (a b : Bool) (w : List Bool) := load t (station t) (a::b::w)

theorem prepared (a b : Bool) (w : List Bool) :
    let r := arrange t a b w
    0<r.left ∧ r.active t=true ∧ r.result t=nor a b ∧
      (r.width (t+1)<r.width t ↔ a=false ∧ b=false) ∧
      (∀ m : Fin w.length, run r.x t (r.pos t+3+↑m.val)=w[m.val]) := by
  let r := arrange t a b w
  have p : r.pos t=station t := ready _ _ _
  have ac : r.active t=true := by rw [active,p];exact selectedStation _
  have g := r.gate t ac
  have y : r.result t=nor a b := by
    rw [g.1,p]
    have e := content t (station t) (a::b::w) ⟨0,by simp⟩
    have f := content t (station t) (a::b::w) ⟨1,by simp⟩
    dsimp only [Fin.val,Int.natCast_zero,Int.add_zero,Int.natCast_one] at e f
    rw [show station t+1+1=station t+2 by omega] at f
    exact congr (congrArg nor e) f
  refine ⟨?_,ac,y,?_,?_⟩
  · change 0<station t-24*↑t
    unfold station
    omega
  · rw [←g.2.1,y]
    simp [nor]
  intro m
  rw [p]
  have e := content t (station t) (a::b::w) ⟨m.val+2,by simp⟩
  dsimp only at e
  rw [show station t+1+↑(m.val+2:Nat)=station t+3+↑m.val by omega] at e
  exact e

end Board
end Rule30.Tide
