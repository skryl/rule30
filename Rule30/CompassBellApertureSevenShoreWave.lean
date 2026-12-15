import Rule30.Simulation

/-!
An alternating half-row ending at even site a meets the left
edge of an arbitrary word. Two ticks advance the left boundary
by two sites and the right boundary by two sites, while apart.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore

def detector : Detector := ⟨1,[false,false,true],by decide⟩

theorem signal (s : Row) :
    detector.fires s ↔ s 1=false ∧ s 2=false ∧ s 3=true := by
  constructor
  · exact fun h => ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨p,q,r⟩ ⟨j,h⟩
  change j<3 at h
  match j with
  | 0 => exact p
  | 1 => exact q
  | 2 => exact r
  | _+3 => omega

def stripe (i : Int) := decide (i%2=0)
def Fixed (s : Row) (a : Int) := ∀ i≤a,s i=stripe i

structure Gap (s : Row) (a b : Int) : Prop where
  even : a%2=0
  left : Fixed s a
  empty : ∀ i,a<i → i<b → s i=false
  right : s b=true

variable {s : Row} {a b : Int}

theorem Fixed.one (h : Fixed s a) (e : a%2=0) : Fixed (step s) a := by
  intro i l
  rw [step,h _ (by omega),h _ l,localRule]
  rcases (show i%2=0 ∨ i%2=1 by omega) with p|p
  · simp [stripe,p,show (i-1)%2≠0 by omega]
  rw [h _ (by omega)]
  simp [stripe,p,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega]

theorem Fixed.forever (h : Fixed s a) (e : a%2=0) (t : Nat) : Fixed (run s t) a := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.one e

theorem Fixed.grow (h : Fixed s a) (e : a%2=0)
    (z : ∀ i,a<i → i≤a+4 → s i=false) : Fixed (run s 2) (a+2) := by
  have g : step s (a+1)=true := by
    rw [step,show a+1-1=a by omega,h _ (by omega),z _ (by omega) (by omega),
      z _ (by omega) (by omega),stripe,e];rfl
  have f (i : Int) (l : a+2≤i) (u : i≤a+3) : step s i=false := by
    rw [step,z _ (by omega) (by omega),z _ (by omega) (by omega),z _ (by omega) (by omega)]
    rfl
  intro i u
  rcases (show i≤a ∨ i=a+1 ∨ i=a+2 by omega) with l|rfl|rfl
  · exact h.forever e 2 i l
  · change step (step s) (a+1)=_
    rw [step,show a+1-1=a by omega,h.one e _ (by omega),g,localRule]
    simp [stripe,e,show (a+1)%2≠0 by omega]
  change step (step s) (a+2)=_
  rw [step,show a+2-1=a+1 by omega,g,f _ (by omega) (by omega),f _ (by omega) (by omega)]
  simp [stripe,localRule,show (a+2)%2=0 by omega]

theorem Gap.blank (g : Gap s a b) (i : Int) (l : a+1<i) (u : i<b-1) :
    step s i=false := by
  rw [step,g.empty _ (by omega) (by omega),g.empty _ (by omega) (by omega),
    g.empty _ (by omega) (by omega)]
  rfl

theorem Gap.cross (g : Gap s a b) (l : a+4<b) : Gap (run s 2) (a+2) (b-2) := by
  refine ⟨by have := g.even;omega,
    g.left.grow g.even (fun i p q => g.empty _ p (by omega)),?_,?_⟩
  · intro i p q
    change step (step s) i=false
    rw [step,g.blank _ (by omega) (by omega),g.blank _ (by omega) (by omega),
      g.blank _ (by omega) (by omega)]
    rfl
  change step (step s) (b-2)=true
  rw [step,g.blank _ (by omega) (by omega),g.blank _ (by omega) (by omega),step,
    g.empty _ (by omega) (by omega),g.empty _ (by omega) (by omega),
    show b-2+1+1=b by omega,g.right]
  rfl

end Rule30.Watched.Control.Seven.Edge.Shore
