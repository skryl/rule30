import Rule30.TwoSixValveTrackBound

/-!
Read a physical service interval through its assigned lanes.
The lock uses only earlier times, the target uses the current
row and the newest phase word comes from a target lane.
-/
namespace Rule30.Two.Six.Valve.Track.Fleet
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def sample (s : Board) (p : Paths) (j : Lane) (t : Nat) := Pipe.live s (p j t) t

def locked (s : Board) (p : Paths) (n : Nat) : Tape :=
  sample s p ⟨6-n,by omega⟩

def requested (s : Board) (p : Paths) (n : Nat) (q : Fin n) :=
  sample s p ⟨7+q.val-n,by omega⟩

def test (s : Board) (p : Paths) (u : Port) (n : Nat) (goal : Tape) (t : Nat) :=
  pulse (locked s p n) u.ref t && decide (∀ j : Fin n, requested s p n j t=goal j.val)

variable {s : Board} {p : Paths} {z : Line} {x : Job} {u v : Port}
variable {n b k t i : Nat} {goal : Tape}

theorem Serves.at_site (g : Serves s p x) (l : 0<x.depth)
    (h : x.lo≤t) (e : t≤x.hi) (j : Lane) :
    p j t=s.tap (index x.depth x.base x.tag j) := by
  rw [g _ _ h e,point,if_neg (by omega)]

theorem Serves.target (g : Serves s p x) (a : Calibrated s)
    (f : Found s (i+n) z) (d : x.depth=i+n) (h : x.lo≤t) (e : t≤x.hi)
    (l : n≤6) (j : Fin n) :
    requested s p n j t=raw s z t (i+j.val) := by
  have := j.isLt
  rw [requested,show (⟨7+j.val-n,by omega⟩ : Lane) = ⟨7-n+j.val,by omega⟩ by apply Fin.ext;simp only;omega,sample,raw,g.at_site (by omega) h e,d,Fleet.target l j.isLt,
    f.taps a (by omega)]

theorem Serves.test (g : Serves s p x) (a : Calibrated s)
    (f : Found s (u.width+n) z) (d : x.depth=u.width+n) (h : x.lo≤t-u.ref.length)
    (e : t≤x.hi) (r : 0<n) (l : n≤6) :
    Fleet.test s p u n goal t=check s z u n goal t := by
  have y : pulse (locked s p n) u.ref t=
      pulse (Pipe.live s (z.sites (u.width-1))) u.ref t := by
    apply causal
    intro k b u'
    rw [locked,sample,g.at_site (by omega) (by omega) (by omega),d,
      Fleet.lock l,f.taps a (by omega)]
  unfold Fleet.test check
  rw [y]
  have w : ∀ j : Fin n, requested s p n j t=raw s z t (u.width+j.val) :=
    g.target a f d (by omega) e l
  simp only [w]

theorem Serves.record (g : Serves s p x) (a : Calibrated s)
    (f : Found s (u.width+n) z) (d : x.depth=u.width+n) (h : x.lo≤t)
    (e : finish (claim s z u i t)≤x.hi) (c : 0<i) (b : i≤n) (l : n≤6) :
    (claim s z u i t).ref=
      window (requested s p n ⟨i-1,by omega⟩) t (2^(i-1)*u.copies) := by
  simp only [finish,claim,if_neg (Nat.ne_of_gt c),window,List.length_ofFn] at e ⊢
  congr 1
  funext j
  have y := g.target a f d (show x.lo≤t+j.val by omega) (by omega) l
    ⟨i-1,by omega⟩
  simp only [raw,show u.width+(i-1)=u.width+i-1 by omega] at y
  exact y.symm

theorem Serves.operand (g : Serves s p x) (l : k<6) (q : x.base+k<x.depth)
    (a : x.lo≤t) (e : t≤x.hi) :
    p ⟨7+k,by omega⟩ t=s.tap (x.base+k) := by
  rw [g.at_site (by omega) a e,Fleet.operand l q]

theorem Serves.flag (g : Serves s p x) (q : x.tag<x.depth)
    (a : x.lo≤t) (e : t≤x.hi) :
    p ⟨13,by decide⟩ t=s.tap x.tag := by
  rw [g.at_site (by omega) a e,Fleet.flag q]

/-- Radius two at operand lane zero suffices for the three
polarity bits and the delayed measurement at the same physical site. -/
theorem Serves.echo (g : Serves s p x) (q : x.base<x.depth)
    (a : x.lo≤t) (e : t+2≤x.hi) :
    let j := s.tap x.base
    let k := Echo.delay (s.after t).row j
    p ⟨7,by decide⟩ t=j ∧ k≤2 ∧
    Pipe.live s (p ⟨7,by decide⟩ (t+k)-↑k) (t+k)=run (s.after t).row k j := by
  dsimp only
  have u := (Echo.bounds (s.after t).row (s.tap x.base)).2
  refine ⟨g.operand (k:=0) (by decide) q a (by omega),u,?_⟩
  have y := g.operand (k:=0) (by decide) q (t:=t+Echo.delay (s.after t).row (s.tap x.base))
    (by omega) (by omega)
  simp only [Nat.add_zero] at y
  rw [y,stationary]

end Rule30.Two.Six.Valve.Track.Fleet
