import Rule30.WatchHeadFeedClock

/-!
At a simultaneous observation the rightmost port locates both banks.
Decode the four upper amounts and the remaining delay of the lower
write from one configuration. The delay decoder simulates a bounded
light cone of that configuration, with the bound read from the row.
-/
namespace Rule30.HeadFeed
open HeadScale (Input Panel radius seat start roof decode)
open HeadRates (State shift tick probe)

def index (x : Row) (r : Nat) :=
  let z := roof x r
  let u := probe x z r 2
  let v := probe x z r 3
  (z-start u-8176-2048*(v/2))/21310

def fifth (x : Row) (r : Nat) :=
  let m := index x r
  distance x (site m) m

structure Capture (c : Input) (x : Row) (l m : Nat) (b : Bool) : Prop where
  positive : 0<m
  aligned : stamp c m=tick (8*l+1)
  panel : Panel x c.state c.p (8*l+1)
  window : Window x (site m) b m

variable {c : Input} {x : Row} {l m : Nat} {b : Bool}

theorem Capture.locate (h : Capture c x l m b) (r : Nat)
    (g : radius c.state c.p (8*l+1)≤r) : index x r=m := by
  rw [index,h.panel.locate r g,h.panel.find r g 2,h.panel.find r g 3,
    show c.state.a 2=c.u from rfl,show c.state.a 3=c.v from rfl,
    show seat c.state (8*l+1)=start c.u+stamp c m by
      rw [h.aligned,seat];rfl,(positions c m).1]
  omega

theorem Capture.read (h : Capture c x l m b) (r : Nat)
    (g : radius c.state c.p (8*l+1)≤r) :
    decode x r=c.state.visit (8*l+1) ∧ index x r=m ∧ fifth x r=span b m ∧
    x (site (index x r))=(fifth x r==0) ∧ x (site (index x r))=(!b) := by
  have z := h.window.now h.positive
  rw [fifth,h.locate r g]
  exact ⟨h.panel.parsed r g,rfl,h.window.decode,z.2.2.1,z.2.1⟩

theorem Capture.live (h : Capture c x l m c.equal) (r : Nat)
    (g : radius c.state c.p (8*l+1)≤r) :
    let a := decode x r
    let u := a.a 2
    let v := a.a 3
    u=c.u+1+4*l ∧ v=c.v+4*l ∧
    fifth x r=(if u=v then m else 0) ∧
    x (site (index x r))=decide (u≠v) ∧
    x (site (index x r))=(fifth x r==0) := by
  obtain ⟨a,z,f,g₀,g₁⟩ := h.read r g
  obtain ⟨up,d,e,_,eq⟩ := c.count l
  dsimp only
  rw [a]
  refine ⟨?_,?_,?_,?_,g₀⟩
  · rw [d,up 2,show c.state.a 2=c.u from rfl,show c.state.bits.rate 2=2 from rfl]
    omega
  · rw [e,up 3,show c.state.a 3=c.v from rfl,show c.state.bits.rate 3=2 from rfl]
    omega
  · simp [f,span,←eq]
  rw [g₁,←eq]
  simp

theorem capture (order : c.low≤c.high) (arm : c.k=true)
    (p : 0<m) (sync : stamp c m=tick (8*l+1)) :
    Capture c (row c m) l m c.equal := by
  refine ⟨p,sync,?_,observe c order arm m⟩
  rw [row,sync]
  exact retained c _ _

theorem redirected (order : c.low≤c.high) (arm : c.k=true)
    (p : 0<m) (sync : stamp c m=tick (8*l+1)) (q : Bool) :
    Capture c (trial c q m) l m q := by
  have h := (capture order arm p sync).panel
  have a : (seat c.state (8*l+1):Int)=c.base+26+↑(stamp c m) := by
    rw [seat,sync,show c.state.a 2=c.u from rfl,Input.base]
    omega
  refine ⟨p,sync,?_,experiment c order arm q m⟩
  constructor
  · intro i hi
    rw [shift,stable c q m _ (by omega)]
    exact h.group i hi
  intro i hi
  rw [shift,stable c q m _ (by omega)]
  exact h.high i hi

end Rule30.HeadFeed
