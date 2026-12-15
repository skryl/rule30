import Rule30.CompassGrowthRead

/-!
The entire state sequence and both observed tests are on one
ordinary Rule 30 run. The current input, index and history are
not arguments of the single-row readout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open Ruler (frame add)

theorem mounted {n : Nat} {p : Point} (h : (layout n).Valid p) :
    let d := layout n
    frame (mount n p) (d.cost p)=mount n (d.next p) := by
  dsimp only
  rw [moved,(layout n).step h];rfl

theorem loop (x y k : Nat) :
    let n := x+y
    let d := layout n
    let b := initial x y
    let t := d.elapsed b k
    let p := iterateSource d.next b k
    let u := code.row (input x y)
    k≤t ∧ d.Valid p ∧ frame u t=mount n p ∧
      frame u (t+d.cost p)=mount n (d.next p) ∧
      d.report (d.next p)=d.command p.j p.out (d.x p) (d.y p) ∧
      ∀ w, precision n p.j≤w →
        read (frame u t) w=(n,p) ∧ read (frame u (t+d.cost p)) (w+1)=(n,d.next p) := by
  let n := x+y
  let d := layout n
  let b := initial x y
  let p := iterateSource d.next b k
  obtain ⟨a,h,_,v⟩ := d.trajectory (installed x y).1 k
  have c : frame (code.row (input x y)) (d.elapsed b k)=mount n p := by
    rw [prepare,seed,moved,v];rfl
  have e : frame (code.row (input x y)) (d.elapsed b k+d.cost p)=mount n (d.next p) := by
    rw [add,c,mounted h]
  refine ⟨a,h,c,e,d.command_step h,?_⟩
  intro w u
  have j : (d.next p).j≤p.j+1 := by
    rw [Deck.next]
    split
    · rw [Deck.change];split <;> simp [Deck.entry]
    exact Nat.le_succ _
  have z : precision n (d.next p).j≤w+1 := by
    change precision n p.j≤w at u
    unfold precision at *
    omega
  rw [c,e]
  exact ⟨decoded n h u,decoded n (d.fresh h) z⟩

def site (n : Nat) (p : Point) (t : Nat) :=
  (n:Int)+(layout n).tap p.control+↑t

/-- Literal direction, final test and selected XOR, in physical
rather than ray coordinates. -/
theorem signal (x y k : Nat) :
    let n := x+y
    let d := layout n
    let b := initial x y
    let p := iterateSource d.next b k
    let t := d.elapsed b k
    let u := code.row (input x y)
    let r := site n p t
    run u t r=p.out ∧ run u t (r+2)=decide (p.age=d.finish p.control) ∧
      run u (t+1) (r+1)=(run u t r ^^ run u t (r+2)) := by
  let n := x+y
  let d := layout n
  let p := iterateSource d.next (initial x y) k
  let t := d.elapsed (initial x y) k
  let u := code.row (input x y)
  let r := d.tap p.control
  obtain ⟨_,h,f,_⟩ := loop x y k
  have g := d.closing h
  have obs (a : Int) : run u t (↑n+a+↑t)=d.row p a := by
    change frame (code.row (input x y)) t (↑n+a)=d.row p a
    rw [f,mount,PhaseReader.atSite,show -(n:Int)+(↑n+a)=a by omega]
  have later : run u (t+1) (↑n+r+↑t+1)=frame (d.row p) 1 r := by
    rw [show (↑n+r+↑t+1:Int)=↑n+r+↑(t+1:Nat) by omega]
    change frame (code.row (input x y)) (t+1) (↑n+r)=_
    rw [add,f,moved,PhaseReader.atSite,show -(n:Int)+(↑n+r)=r by omega]
  change run u t (↑n+r+↑t)=p.out ∧ run u t (↑n+r+↑t+2)=_ ∧
    run u (t+1) (↑n+r+↑t+1)=(run u t (↑n+r+↑t) ^^ run u t (↑n+r+↑t+2))
  rw [show (↑n+r+↑t+2:Int)=↑n+(r+2)+↑t by omega,obs,obs,later]
  exact ⟨g.bit,g.zero,g.write⟩

/-- Every valid state on every later level is actually visited.
This includes every unit increment, with no resupply at a turn. -/
theorem visited (x y : Nat) {p : Point} (h : (layout (x+y)).Valid p) (u : 0<p.j) :
    let d := layout (x+y)
    let b := initial x y
    ∃ k, iterateSource d.next b k=p ∧
      frame (code.row (input x y)) (d.elapsed b k)=mount (x+y) p := by
  let d := layout (x+y)
  let b := initial x y
  obtain ⟨k,e⟩ := d.levels (installed x y).1 (p.j-1)
  rw [show (initial x y).j+(p.j-1)+1=p.j by change 0+(p.j-1)+1=p.j;omega] at e
  have start : ∃ m, iterateSource d.next b m=d.entry p.j p.out := by
    cases p.out with
    | true => exact ⟨k,e⟩
    | false =>
      obtain ⟨i,f⟩ := d.turn (d.first p.j true)
      exact ⟨k+i,by rw [d.combine,e,f];rfl⟩
  obtain ⟨m,f⟩ := start
  have a : d.start+(p.age-d.start)=p.age := Nat.add_sub_of_le h.1
  let r := m+(p.age-d.start)
  have q : iterateSource d.next b r=p := by
    unfold r
    rw [d.combine,f,d.slide _ (by
      change d.start+(p.age-d.start)≤d.finish p.control
      rw [a];exact h.2)]
    change Point.mk p.j p.out (d.start+(p.age-d.start))=p
    rw [a]
  refine ⟨r,q,?_⟩
  have w := (loop x y r).2.2.1
  rw [←q];exact w

theorem more (d : Deck) (bound : Nat) :
    ∃ j, bound<j ∧ 0<d.gain j := by
  apply Classical.byContradiction
  intro falseGrowth
  have flat (j : Nat) (h : bound<j) : d.total (j+1)=d.total j := by
    have a := d.nondecreasing j
    by_cases e : d.total (j+1)=d.total j
    · exact e
    exact False.elim (falseGrowth ⟨j,h,by unfold Deck.gain;omega⟩)
  have same (k : Nat) : d.total (bound+1+k)=d.total (bound+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [←Nat.add_assoc,flat _ (by omega),ih]
  have v := d.reach (bound+1+(2*d.total (bound+1)+2*d.pad+4))
  rw [same] at v
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth
