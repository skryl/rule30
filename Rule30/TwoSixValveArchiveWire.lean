import Rule30.TwoSixValveArchive

/-!
An entire written symbol can use simultaneous raw comparisons
against a protected earlier symbol. The earliest hit is identical
to a normal aligned request. No saved digit enters the comparison.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Port Line Found Valid First)
open Learn (project)

def Source (s : Board) (u : Port) (i d : Nat) :=
  i+3≤u.width ∧ ∀ j, j<3 → (s.after u.now).read (i+j)=d.testBit j

def compare (s : Board) (z : Line) (u : Port) (i k t : Nat) :=
  Learn.clock (Pipe.live s (z.sites (u.width-1))) u.width u.now (t-u.now) &&
    decide (∀ j : Fin (6-k), Track.raw s z t (u.width+j.val)=
      if k+j.val<3 then Track.raw s z t (i+(k+j.val)) else true)

def Mirror (s : Board) (u : Port) (i k : Nat) (v : Port) :=
  ∃ z, Found s (u.width+(6-k)) z ∧
    ∃ b, Learn.Schedule (Pipe.live s (z.sites (u.width-2))) (project z) u.width u.now 0 b ∧
      ∃ t, First (compare s z u i k) b t ∧ v=Track.claim s z u (3-k) t

variable {s : Board} {u v : Port} {z : Line} {i k t d j o : Nat}

theorem source (g : Log.cell (s.after u.now) o j=d) (l : Log.address o j+3≤u.width) :
    Source s u (Log.address o j) d := by
  refine ⟨l,?_⟩
  have y : ∀ a b c : Bool, ∀ d : Nat, Log.triple a b c=d →
      a=d.testBit 0 ∧ b=d.testBit 1 ∧ c=d.testBit 2 := by
    rintro a b c _ rfl
    cases a <;> cases b <;> cases c <;> decide
  obtain ⟨a,b,c⟩ := y _ _ _ _ g
  intro r e
  have : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem equal (h : Valid s u) (f : Found s (u.width+(6-k)) z) (a : k≤3)
    (g : Source s u i d) (e : Track.launch u z 0≤t) :
    compare s z u i k t=Track.check s z u (6-k) (fun j => Log.target d (k+j)) t := by
  rw [←Learn.position_eq h f (by omega) e]
  simp only [compare,Learn.contacts,Learn.strip,project]
  cases c : Learn.clock (Pipe.live s (z.sites (u.width-1))) u.width u.now (t-u.now) with
  | false => rfl
  | true =>
    rw [f.taps h.1 (by omega)] at c
    obtain ⟨r,p⟩ := (Learn.clock_exact h.1 _ _ _).mp c
    have l := g.1
    have b : u.now≤t := by unfold Track.launch at e;omega
    have y (j : Fin (6-k)) :
        (if k+j.val<3 then Track.raw s z t (i+(k+j.val)) else true)=Log.target d (k+j.val) := by
      unfold Log.target
      split
      · rw [Track.raw,f.taps h.1 (by omega)]
        change Pipe.input s t _=_
        rw [show t=u.now+2^u.width*r by omega,steady h.1 (by omega),Pipe.read h.1]
        exact g.2 _ (by omega)
      rfl
    simp only [y]
    rfl

theorem mirror (h : Valid s u) (a : k≤3) (g : Source s u i d) :
    Mirror s u i k v ↔
    Track.Move s u 0 (6-k) (fun j => Log.target d (k+j)) (3-k) v := by
  constructor
  · rintro ⟨z,f,b,p,t,r,rfl⟩
    rw [p.unique (Learn.position_launch h f (by omega) 0)] at r
    exact ⟨z,f,t,Dual.Pulse.first_equal r (fun _ e _ => (equal h f a g e).symm),rfl⟩
  rintro ⟨z,f,t,r,rfl⟩
  exact ⟨z,f,_,Learn.position_launch h f (by omega) 0,t,
    Dual.Pulse.first_equal r (fun _ e _ => equal h f a g e),rfl⟩

end Rule30.Two.Six.Valve.Archive
