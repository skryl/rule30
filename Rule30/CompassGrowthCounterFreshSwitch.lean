import Rule30.CompassGrowthCounterFreshLoop

/-!
At every completed selector a single-site intervention can choose
either exit. The very same observer decodes all future instructions
of the selected path, including all its later growth rounds.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
open Ruler (frame add)
open Stop (odd)
open Two (Config)

variable {z : Row} {s : Int} {u : Record} {m : Nat}

def Record.set (w : Record) (b : Bool) : Record :=
  {w with data:=replace w.data w.key.aux (!b)}

def exit (m : Nat) (b : Bool) : Config PC := ⟨if b then .correct else .testY,0,3*m/2⟩

theorem Ready.replace_at (g : Ready z s) {i : Int} (l : s<i) (r : i<0) (b : Bool) :
    Ready (replace z i b) s := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [replace,if_neg (by omega),g.edge.1]
  · intro j hj
    rw [replace,if_neg (by omega),g.edge.2 _ hj]
  intro j hj
  rw [replace,if_neg (by omega),g.high _ hj]

theorem Legal.completed (g : Legal u (test m)) :
    let w := u.post
    u.data u.key.aux=odd m ∧ w.data w.key.aux=(!odd m) ∧
      follow u=w.resume ∧ w.key.mass=m ∧
      Ready w.data w.edge ∧ w.edge<w.key.aux ∧ w.key.aux<0 := by
  have e : u.watch=.copy (odd m) := by rw [g.readout.2];simp [test,expect]
  obtain ⟨a,z,s,h,rfl⟩ := g
  have d : 0<m := a.1
  obtain ⟨k,b,_,l,r⟩ := h.posted d
  have c := h.received d
  rw [follow,e]
  exact ⟨c.1,c.2,rfl,rfl,k,l,r⟩

theorem Legal.route (g : Legal u (test m)) (b : Bool) :
    let w := u.post.set b
    let n := Scale.route m b
    w.choice=b ∧ w.target=n ∧
      2*pause w.edge n<w.travel ∧ Legal w.resume (returnTo n b) := by
  obtain ⟨_,_,_,e,h,l,r⟩ := g.completed
  let w := u.post.set b
  have a : Ready w.data w.edge := h.replace_at l r (!b)
  have c : w.choice=b := by simp [w,Record.set,Record.choice,replace]
  have q : w.key.mass=m := e
  have k : w.target=Scale.route m b := by rw [Record.target,q,c]
  have p : 0<m := g.1.1
  have t : 0<w.target := by rw [k,Scale.route];omega
  have d := Legal.renew (u:=w) a t
  rw [k,c] at d
  exact ⟨c,k,d.2,d.1⟩

theorem Legal.persist (g : Legal u (test m)) (b : Bool) (k : Nat) :
    let w := u.post.set b
    let v := w.resume
    let a := state v k
    let t := w.travel+elapsed v k
    k<t ∧ a.data=frame w.data t ∧
      a.read=iterateSource (Two.step (program false)) (exit m b) k ∧
      0<a.delay ∧ elapsed v k+a.delay=elapsed v (k+1) := by
  obtain ⟨_,_,l,r⟩ := g.route b
  obtain ⟨_,f,j,c,_⟩ := r.trajectory k
  rw [balances] at c
  dsimp only
  refine ⟨by omega,?_,c,r.schedule k⟩
  rw [f,add]
  rfl

theorem Legal.contrast (g : Legal u (test m)) :
    let w := u.post
    let v := w.set (!odd m)
    let i := w.key.aux
    w.set (odd m)=w ∧
    v.data i=(!w.data i) ∧ (∀ j, j≠i → v.data j=w.data j) ∧
    v.target≠w.target ∧
    w.resume.read=exit m (odd m) ∧ v.resume.read=exit m (!odd m) := by
  obtain ⟨_,a,_,d,_⟩ := g.completed
  have b : u.post.set (odd m)=u.post := by
    have e : replace u.post.data u.post.key.aux (!odd m)=u.post.data := by
      funext i
      rw [replace]
      split
      · rename_i h;rw [h,a]
      rfl
    rw [Record.set,e]
  have c := g.route (odd m)
  have f := g.route (!odd m)
  rw [b] at c
  have k := (g.persist (odd m) 0).2.2.1
  rw [b] at k
  dsimp only
  refine ⟨b,?_,?_,?_,k,(g.persist (!odd m) 0).2.2.1⟩
  · simp [Record.set,replace,a]
  · intro j l
    simp [Record.set,replace,l]
  rw [f.2.1,c.2.1]
  cases odd m <;> simp [Scale.route]

def atTest (x y j : Nat) := state (beginAt x y) (count x y j)
def outcome (x y j : Nat) := (atTest x y j).post.choice

theorem reached (x y j : Nat) : Legal (atTest x y j) (test (amount x y j)) := by
  have a := ((installed x y).trajectory (count x y j)).1
  rw [visits] at a
  exact a

theorem measured (x y j : Nat) : outcome x y j=Scale.outcome x y j := by
  rw [outcome,Record.choice,(reached x y j).completed.2.1,Bool.not_not]
  exact (Scale.physical x y j).2.2.2.1.symm

theorem aperiodic (x y start period : Nat) (p : 0<period) :
    ¬∀ j≥start, outcome x y (j+period)=outcome x y j := by
  intro h
  apply Scale.aperiodic x y start period p
  intro j l
  rw [←measured,←measured]
  exact h _ l

theorem switch (x y j : Nat) :
    let u := atTest x y j
    let m := amount x y j
    let w := u.post
    let v := w.set (!odd m)
    let i := w.key.aux
    let t := elapsed (beginAt x y) (count x y j)+u.key.lag
    w.data=frame (code.row (Growth.input x y)) t ∧
      v.data i=(!w.data i) ∧ (∀ a, a≠i → v.data a=w.data a) ∧
      v.target≠w.target ∧
      (∀ b k, let r := w.set b
              let s := state r.resume k
              let d := r.travel+elapsed r.resume k
              k<d ∧ s.data=frame r.data d ∧
                s.read=iterateSource (Two.step (program false)) (exit m b) k) := by
  have g := reached x y j
  obtain ⟨_,e,f,a,_⟩ := g.contrast
  refine ⟨?_,e,f,a,?_⟩
  · have c : (atTest x y j).data=frame (code.row (Growth.input x y))
        (elapsed (beginAt x y) (count x y j)) := (loop x y _).1
    rw [add,←c];rfl
  intro b k
  obtain ⟨l,t,r,_⟩ := g.persist b k
  exact ⟨l,t,r⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
