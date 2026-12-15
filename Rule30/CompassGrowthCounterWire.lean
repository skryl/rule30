import Rule30.CompassGrowthCounterRead

/-!
Control interventions on both DECJZ labels. At the Y-zero test
one marker writes both the immediate decision and the launch of
the subsequent X tests, four taps lower.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
open Ruler (frame add)
open Pulse (Path travel)

variable (q : Track)

def last (j : Nat) (o : Bool) := Slot.move j o (q.finish j)

theorem final (j : Nat) (o : Bool) : q.Valid (q.last j o) :=
  ⟨(q.bounds _).2.1,Nat.le_refl _⟩

theorem end_state (j : Nat) (o : Bool) :
    q.report (q.last j o)=
      if o then ⟨.testX,0,q.n+j⟩ else ⟨.testY,q.n+j,0⟩ := by
  cases o <;> simp [last,report,q.size,Nat.add_sub_cancel_left]

/-- On any successful decrement, setting just the flag forces
the other successor PC at the raw write. -/
theorem force {p : Slot} (h : q.Valid p) (t : q.test p)
    (u : q.age p<q.finish p.index) :
    let z := q.row p
    let r := q.ray p.index
    let y := replace z (r+2) true
    z (r+2)=false ∧ y r=z r ∧ frame y 1 r=(!frame z 1 r) ∧
      jump (q.report p).pc (frame y 1 r)≠(q.report (q.next p)).pc := by
  let z := q.row p
  let r := q.ray p.index
  let y := replace z (r+2) true
  have a : z (r+2)=false := (q.gate h).flag.trans (decide_eq_false (Nat.ne_of_lt u))
  have b : y r=z r := by rw [show y=replace z (r+2) true from rfl,replace,if_neg (by omega)]
  have c : frame z 1 r=z r := by
    have f : frame z 1 r=(z r ^^ z (r+2)) := (q.gate h).write
    rw [f,a];simp
  have d : frame y 1 r=(!frame z 1 r) := by
    have e : y (r+2)=true := by simp [y,replace]
    rw [Pulse.update,Ruler.origin,b,e,c];simp
  refine ⟨a,b,d,?_⟩
  change jump (q.report p).pc (frame y 1 r)≠_
  rw [d,q.branch h]
  change jump (q.report p).pc (!frame z 1 r)≠jump (q.report p).pc (frame z 1 r)
  rcases t with e|e <;> rw [e] <;> cases frame z 1 r <;> decide

theorem lower {j : Nat} {s : Nat} (h : q.Valid (.move j false s)) :
    q.Contact (.move j false s) (4*(j+1)) false := by
  have e : s≤q.finish (j+1) := Nat.le_trans h.2 (Nat.le_trans (Nat.le_add_right _ _) (q.slack j))
  exact q.contact h _ 1 e (by
    change 32*q.period j=q.period (j+1)*2
    rw [q.stride];omega)

def gap (j : Nat) := q.finish (j+1)-q.finish j

theorem distance_time (j : Nat) :
    travel (q.ray (j+1)) (q.d.tip (q.finish j))=q.gap j+1 := by
  have h : q.d.tip (q.finish (j+1))=q.ray (j+1)+1 ∨
           q.d.tip (q.finish (j+1))=q.ray (j+1)+2 :=
    (q.d.tape.deeper (4*(j+1))).positions
  have a := q.slack j
  unfold travel gap Deck.tip at *
  omega

theorem reach_growth (j : Nat) :
    frame (q.row (q.last j false)) (q.gap j)=q.row (.grow j) := by
  have a := q.slack j
  rw [last,row,row,←add]
  apply congrArg (frame q.d.tape.e.seed)
  simp [time,base,Slot.phase,Slot.index,age,q.stride,gap]
  omega

theorem feed (j : Nat) :
    let z := q.row (q.last j false)
    let y := Pulse.Socket.replace z (q.d.tip (q.finish j)) false
    let u := q.row (.grow j)
    let r := q.ray (j+1)
    z (q.ray j+2)=true ∧ frame z 1 (q.ray j)=true ∧
      z r=false ∧ frame z (q.gap j)=u ∧ u r=false ∧ u (r+2)=true ∧
      frame z (q.gap j+1) r=true ∧ frame y (q.gap j+1) r=false ∧
      q.row (q.entry (j+1) true) r=frame z (q.gap j+1) r := by
  let z := q.row (q.last j false)
  let r := q.ray (j+1)
  have h := q.gate (q.final j false)
  have e := q.lower (q.final j false)
  have f := q.gate (p:=.grow j) True.intro
  have g := q.gate (q.first (j+1) true)
  have a : Path z r (q.d.tip (q.finish j)) true := e.marker
  have b : z r=false := e.bit
  have c := a.send
  have u : travel r (q.d.tip (q.finish j))=q.gap j+1 := q.distance_time j
  rw [u,b] at c
  have v := a.diagnostic
  rw [u,c] at v
  have w : frame z 1 (q.ray j)=true := by
    have x : frame z 1 (q.ray j)=(false ^^ true) :=
      h.write.trans (congr (congrArg Bool.xor h.bit) (h.flag.trans (decide_eq_true rfl)))
    exact x
  exact ⟨h.flag.trans (decide_eq_true rfl),w,b,q.reach_growth j,f.bit,
    f.flag.trans (decide_eq_true rfl),c,v,g.bit.trans c.symm⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
