import Rule30.ForwardLoomBlinkSetup

/-! The launch schedule is an external hypothesis. The complete
parse at a supplied event fixes these three ordinary cells. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Pulse (Word)

def Window (c a : Clock) (i : Nat) :=
  ∀(x : Row) (b : Bool) (v : Word), c.parse x (3*i) (b::v)=true →
    ∀d : Int,0≤d → d≤2 →
      x (slot c i-d)=a.row (launch (3*i) [b]) (slot a i-d)

variable {p : Plan} {c a u : Clock} {i : Nat} {x : Row} {b : Bool} {v : Word}

theorem used (g : c.parse x (3*i) (b::v)=true) {z : Int} (l : 0≤z) (r : z≤2) :
    x (slot c i-z)=c.row (c.offset (launch (3*i) (b::v))
      (precision (3*i) (b::v))) (slot c i-z) := by
  have h : 3*i+4<precision (3*i) (b::v) := by unfold precision;rw [List.length_cons];omega
  have := c.decreasing h
  have := span c i
  have := bound c i
  exact (c.band ..).mp g _ (by omega) (by omega)

theorem initial (a : Clock) (i e : Nat) : Window (age a e) a i := by
  intro x b v g d l r
  let j := precision (3*i) (b::v)
  let n := launch (3*i) (b::v)
  have h : 3*i+4<j := by unfold j precision;rw [List.length_cons];omega
  have := a.decreasing h
  have := span a i
  rw [used g l r,aged,show slot (age a e) i=slot a i from location ..,
    show e+(age a e).offset n j=n+2^j*(e+1) from (age a e).offset_age n j,
    a.periodic _ _ _ _ (by omega),show n=_ from apart i b v,
    a.periodic _ _ _ _ (by omega)]

theorem Window.transport (h : Window c a i) (e : u.E=c.E)
    (g : ∀(n : Nat) (d : Int),0≤d → d≤2 →
      u.row n (slot u i-d)=c.row n (slot c i-d)) : Window u a i := by
  intro x b v k d l r
  rw [used k l r,g _ _ l r,show u.offset _ _=c.offset (launch (3*i) (b::v))
    (precision (3*i) (b::v)) by rw [Clock.offset,Clock.offset,e]]
  exact h _ _ v ((c.band ..).mpr (by intros;rfl)) _ l r

theorem Window.entry (h : Window c a i) (f : Built p a i)
    (e : c.parse x (3*i) (b::v)=true) : Entry p i b x (slot c i) :=
  (f b).transfer (h _ _ _ e)

theorem Window.run (h : Window c a i) {n : Nat} (e : c.E+n=launch (3*i) (b::v))
    {d : Int} (l : 0≤d) (r : d≤2) :
    Rule30.run c.x (c.P*n) (slot c i+↑(c.P*n:Nat)-d)=a.row (launch (3*i) [b]) (slot a i-d) := by
  rw [show slot c i+↑(c.P*n:Nat)-d=slot c i-d+↑(c.P*n:Nat) by omega]
  exact h _ _ _ ((c.parsed e ..).mpr ⟨rfl,rfl⟩) d l r

theorem Window.live (h : Window c a i) (f : Built p a i)
    {n : Nat} (e : c.E+n=launch (3*i) (b::v)) :
    Entry p i b (Rule30.run c.x (c.P*n)) (slot c i+↑(c.P*n:Nat)) :=
  (f b).transfer (fun _ l r => h.run e l r)

end Rule30.ForwardLoom.Blink
