import Rule30.HiddenTileHollyNinePass

/-! Convert a finite family of eastbound lane entries to a common
receiver window. The arrival may occur at a different time, phase
and launch position for every stored value. -/
namespace Rule30.TagRelay.Transit
open HiddenTile
open Rotor.Front.Pair.Compass (Lane stock bit Aligned)
open Ruler (frame)
open Fir (view)

structure Plan (A : Type) where
  phase : Nat
  base : Nat
  origin : Int
  margin : Nat
  offset : A → Nat
  start : A → Nat
  place : A → Int
  extra : A → Nat
  geometry : ∀i,
    start i+10*extra i=base+9*offset i ∧
    place i-9*extra i=origin+2*offset i ∧
    origin-9*margin+2*offset i+2*start i≤ -64
  aligned : ∀i, Aligned .right (phase+start i) (place i-3)
  center : (95+origin+11*↑(phase+base))%101=93

variable {A : Type} {p : Plan A} {i : A} {x y : Row} {n t : Nat} {j : Int}

def Plan.rail (p : Plan A) (n : Nat) := p.origin-9*n
def Plan.date (p : Plan A) (n : Nat) := p.base+10*n
def Plan.atRay (p : Plan A) (x : Row) (n k : Nat) :=
  frame x (p.date n+9*k) (p.rail n+2*k)
def Plan.port (p : Plan A) (x : Row) (n W : Nat) :=
  view (frame x (p.date n)) (p.rail n-W)

def Entered (p : Plan A) (x : Row) (i : A) :=
  (∀j,j< -64 → x j=stock p.phase j) ∧
    Lane .right (frame x (p.start i)) (p.phase+p.start i) (p.place i-3)

def Sent (p : Plan A) (x : Row) (n : Nat) (i : A) :=
  p.margin≤n ∧ ∃y,Entered p y i ∧ ∀j,p.rail n-2≤j → x j=y j

/-- Bare stock until the selected delay. At delivery the whole
lower interval is known up to one site after the first changed cell. -/
def Contact (x : Row) (W d : Nat) :=
  (∀t,t<9*d → ∀j : Int,↑W≤j → j<↑W+2 → frame x t j=bit (93+11*↑t+(j-↑W))) ∧
  ∀j : Nat,j<2*d+2 → frame x (9*d) (↑W+↑j)=
    if j=2*d then false else bit (93+11*↑(9*d)+j)

theorem Plan.travel (p : Plan A) (n : Nat) (i : A) :
    p.date n+9*p.offset i=p.start i+10*(n+p.extra i) ∧
    p.place i-3-9*↑(n+p.extra i:Nat)=p.rail n+2*p.offset i-3 := by
  have h := p.geometry i
  unfold Plan.rail Plan.date
  omega

theorem Sent.early (h : Sent p x n i) (l : t<p.date n+9*p.offset i)
    (a : p.rail n-2≤j) (b : j<p.rail n+2*p.offset i) : frame x t j=stock (p.phase+t) j := by
  obtain ⟨m,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  by_cases u : t<p.start i
  · rw [←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ v
    have := p.geometry i
    unfold Plan.rail at b
    exact g.1 _ (by omega)
  have w := p.travel n i
  have z := Ivy.secure g.2 (n+p.extra i) (t-p.start i) (by omega) j (by omega)
  rwa [←Ruler.add,show p.start i+(t-p.start i)=t by omega,
    show p.phase+p.start i+(t-p.start i)=p.phase+t by omega] at z

theorem Sent.last (h : Sent p x n i) (a : p.rail n-2≤j)
    (b : j≤p.rail n+2*p.offset i+1) :
    frame x (p.date n+9*p.offset i) j=
      if j=p.rail n+2*p.offset i then false else stock (p.phase+(p.date n+9*p.offset i)) j := by
  obtain ⟨_,y,g,e⟩ := h
  rw [Ruler.same e _ _ a]
  have w := p.travel n i
  have z := Ivy.reached (g.2.right (n+p.extra i)).1 j (by omega)
  rwa [←Ruler.add,←w.1,Nat.add_assoc,←w.1,w.2,
    show p.rail n+2*↑(p.offset i)-3+3=p.rail n+2*↑(p.offset i) by omega] at z

theorem Sent.fence (h : Sent p x n i) (l : t≤p.date n)
    (a : p.rail n-2≤j) (b : j<p.rail n) : frame x t j=stock (p.phase+t) j := by
  by_cases u : t<p.date n+9*p.offset i
  · exact h.early u a (by omega)
  rw [show t=p.date n+9*p.offset i by omega,h.last a (by omega),if_neg (by omega)]

theorem Sent.contact (h : Sent p x n i) (W : Nat) : Contact (p.port x n W) W (p.offset i) := by
  have u := p.center
  constructor
  · intro t l j a b
    rw [Plan.port,Holly.Home.Nine.frameView,←Ruler.add,h.early (by omega) (by omega)
      (by omega),stock]
    exact bit.same (by unfold Plan.rail Plan.date;omega)
  intro j l
  rw [Plan.port,Holly.Home.Nine.frameView,←Ruler.add,h.last (by omega) (by omega),stock,
    bit.same (j:=93+11*↑(9*p.offset i)+j) (by unfold Plan.rail Plan.date;omega)]
  simp only [show p.rail n-↑W+(↑W+↑j)=p.rail n+2*↑(p.offset i) ↔ j=2*p.offset i by omega]

theorem Sent.first (h : Sent p x n i) (k : Nat) (l : k≤p.offset i) :
    p.atRay x n k=decide (k<p.offset i) := by
  have u := p.center
  unfold Plan.atRay
  by_cases a : k<p.offset i
  · rw [h.early (by omega) (by omega) (by omega),stock,
        bit.same (j:=93) (by unfold Plan.rail Plan.date;omega),decide_eq_true a]
    decide
  rw [show k=p.offset i by omega,h.last (by omega) (by omega),if_pos rfl,
      decide_eq_false (by omega : ¬p.offset i<p.offset i)]

end Rule30.TagRelay.Transit
