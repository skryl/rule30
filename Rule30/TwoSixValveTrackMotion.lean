import Rule30.TwoSixValveTrackLine

/-!
Physical trajectories relative to the east-moving frame. The
probe watching the previous tap stays fixed until success and
then travels to the new tap. The other follows the candidate
one cell west per pulse, then stays at the new tap.
-/
namespace Rule30.Two.Six.Valve.Track
open Mux.Walk (UnitSpeed scan)
open Ray.Field (Board)

def drive (a b : Int) (t : Nat) := max b (a-↑t)

theorem mobile (a b : Int) : UnitSpeed (drive a b) := by
  intro t
  unfold drive
  omega

theorem arrive {a b : Int} (l : b≤a) {n : Nat} (e : a-b≤n) :
    drive a b 0=a ∧ drive a b n=b := by
  unfold drive
  omega

def watcher (u : Line) (t : Nat) (j : Int) (k : Nat) := drive u.prev j (k-t)

def scanner (u : Line) (t k : Nat) := scan u.prev u.width (min k t)

variable {s : Board} {u : Line} {i t n : Nat} {j : Int}

theorem speed (u : Line) (t : Nat) (j : Int) :
    UnitSpeed (watcher u t j) ∧ UnitSpeed (scanner u t) := by
  constructor
  · intro k
    unfold watcher drive
    omega
  intro k
  unfold scanner
  by_cases l : k<t
  · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
    exact Mux.Walk.mobile _ _ _
  rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
  omega

theorem watcher_on (l : j≤u.prev) (d : i≤t) : watcher u t j i=u.prev := by
  unfold watcher drive
  omega

theorem scanning {a : Nat} (e : i≤t) (l : 2^u.width*a≤i) (d : i≤2^u.width*(a+1)) :
    let q := u.prev-↑a-1
    q=scanner u t i ∨ q=scanner u t i-1 := by
  have g := Mux.Walk.covers_interval u.prev _ _ _ l d
  rw [scanner,Nat.min_eq_left e]
  dsimp only
  omega

theorem handoff (h : Sound s u) (x : Search s u (u.prev-1) 0 t j n) :
    let g := (u.prev-j).toNat
    let v := add s u t j n
    watcher u t j 0=u.prev ∧ scanner u t 0=u.prev ∧
    watcher u t j (t+g)=v.prev ∧ v.prev=j ∧ ∀ k, t≤k → scanner u t k=j := by
  have y := h.begin
  obtain ⟨rfl,rfl,rfl⟩ := x.unique h.find
  simp only [watcher,drive,scanner,Nat.zero_sub,Nat.min_eq_left (Nat.zero_le _),
    Nat.add_sub_cancel_left,Int.natCast_zero,Int.sub_zero]
  have e : scan u.prev u.width 0=u.prev := by simp [scan]
  rw [e]
  have d : (add s u (2^u.width*gap s u) (s.tap u.width) (2^u.width)).prev=s.tap u.width := by
    simp [Line.prev,add]
  rw [d]
  refine ⟨by omega,rfl,by omega,rfl,?_⟩
  intro k l
  rw [Nat.min_eq_right l,Mux.Walk.position]
  unfold gap
  omega

/-- All observations needed for the new word lie in the last
candidate interval or the catch-up interval. -/
theorem recorded (h : Sound s u) (x : Search s u (u.prev-1) 0 t j n)
    {k : Nat} (a : (add s u t j n).now-n≤u.now+k) (b : u.now+k<(add s u t j n).now) :
    j=scanner u t k ∨ j=scanner u t k-1 := by
  by_cases l : t≤k
  · exact Or.inl ((handoff h x).2.2.2.2 k l).symm
  obtain ⟨rfl,rfl,rfl⟩ := x.unique h.find
  have y := h.begin
  have p : 0<gap s u := by unfold gap;omega
  have q : 2^u.width*(gap s u-1)+2^u.width=2^u.width*gap s u := by
    rw [←Nat.mul_succ,show (gap s u-1).succ=gap s u by omega]
  simp only [add] at a b
  have w := scanning (Nat.le_of_not_le l) (show 2^u.width*(gap s u-1)≤k by omega)
    (by rw [Nat.sub_add_cancel p];omega)
  dsimp only at w
  have v : u.prev-↑(gap s u-1)-1=s.tap u.width := by unfold gap;omega
  rw [v] at w
  exact w

end Rule30.Two.Six.Valve.Track
