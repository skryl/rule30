import Rule30.Quad.WaveTrack

/-! The control used by the second address comes from a literal
stored cell. Its influence survives at every later use. All
substitutions in this file are separate causality experiments. -/
namespace Rule30.Quad.Wave
open Ruler Glider

def delta (x : Row) (t : Nat) (k : Int) := x k ^^ frame x t k

def flip (x : Row) (k : Int) := Courier.set x k (!x k)

structure Readout (x : Row) (j : Int) (u : Mode) : Prop where
  first : delta x u.first (j-1)=(!x j) ∧ delta x u.first (j-2)=x j
  second : let y := frame x u.first
           delta y (u.second-u.first) (j-2)=y (j-1) ∧
             delta y (u.second-u.first) (j-3)=(!y (j-1))
  answer : let y := frame x u.first
           y (j-3)=x (j-3) ∧
             delta x u.finish (j-3)=(if x j then y (j-2) else y (j-1))
  restore : frame x u.finish (j-1)=x (j-1) ∧ frame x u.finish (j-2)=x (j-2)

variable {x y : Row} {j : Int} {u : Mode} {P : Nat}

theorem Written.choice (h : Written x j u) :
    delta x (u.second-u.first) (j-2)=x (j-1) ∧
    delta x (u.second-u.first) (j-3)=(!x (j-1)) := by
  have a := congrArg Bits.a h.route
  have b := congrArg Bits.z h.route
  simp only [cells,Bits.route] at a b
  simp [delta,a,b]

theorem Open.readout (h : Open x j u) : Readout x j u := by
  have a := congrArg Bits.a h.write
  have b := congrArg Bits.b h.write
  have z := congrArg Bits.z h.write
  have g := congrArg Bits.z h.finish
  simp only [cells,Bits.write] at a b z g
  refine ⟨by simp [delta,a,b],h.later.choice,⟨z,?_⟩,
    congrArg Bits.b h.finish,congrArg Bits.a h.finish⟩
  dsimp only
  rw [delta,g,a,b]
  cases x j <;> simp

theorem Track.repeat (h : Track x j u P) (m : Nat) :
    let z := frame x (P*m)
    Readout z j u ∧ z j=(x j ^^ decide (m%2=1)) ∧
    frame x (P*(m+1)) j=frame z u.finish j := by
  have g := h.always m
  rw [Nat.mul_succ,add]
  exact ⟨g.gate.readout,h.edge.parity m,g.returned.2⟩

theorem Track.written (h : Track x j u P) (e : ∀ i>j,y i=frame x u.first i) (m : Nat) :
    Written (frame y (P*m)) j u := by
  apply (h.always m).gate.later.keep
  intro i hi
  rw [←add,Nat.add_comm (P*m),add]
  exact same (a:=j+1) (fun k hk => e k (by omega)) (P*m) i (by omega)

theorem Track.reread (h : Track x j u P) (e : ∀ i>j,y i=frame x u.first i) (m : Nat) :
    let v := cells y j
    let r := frame y (P*16*m)
    cells r j=v ∧ cells (frame r (u.second-u.first)) j=v.route ∧
      cells (frame r (u.finish-u.first)) j=v.send := by
  have a := ((h.edge.fixed.shift u.first).keep e).four m
  have g := h.written e (16*m)
  rw [←Nat.mul_assoc] at g
  exact ⟨a,g.route.trans (congrArg Bits.route a),g.send.trans (congrArg Bits.send a)⟩

private theorem changed (x : Row) (j : Int) : Rightmost (flip x j) x j := by
  constructor
  · simp [flip,Courier.set]
  intro k h
  rw [flip,Courier.set,if_neg (by omega)]

/-- In the two copies the identity of the second target differs
on *every* future visit. No later intervention is made. -/
theorem Track.redirect (h : Track x j u P) (m : Nat) :
    let z := frame x u.first
    let a := frame z (P*m)
    let b := frame (flip z (j-1)) (P*m)
    a (j-1)≠b (j-1) ∧
    delta a (u.second-u.first) (j-2)≠delta b (u.second-u.first) (j-2) ∧
    delta a (u.second-u.first) (j-3)≠delta b (u.second-u.first) (j-3) := by
  have e := changed (frame x u.first) (j-1)
  have f := (front e (P*m)).1
  obtain ⟨a,b⟩ := (h.written (y:=frame x u.first) (fun _ _ => rfl) m).choice
  obtain ⟨c,d⟩ := (h.written (y:=flip (frame x u.first) (j-1)) (fun k hk => e.2 k (by omega)) m).choice
  dsimp only
  rw [a,b,c,d]
  exact ⟨Ne.symm f,Ne.symm f,by simpa using Ne.symm f⟩

def selected (j : Int) (c : Bool) := if c then j-2 else j-1

/-- Restoring just the selected member of the first pair to its old
value reverses the literal answer now and every sixteen visits. -/
theorem Track.undo (h : Track x j u P) (m : Nat) :
    let z := frame x u.first
    let k := selected j (x j)
    let y := flip z k
    y k=x k ∧ (∀ i,i≠k → y i=z i) ∧
    frame y (P*16*m+(u.finish-u.first)) (j-3)=(!frame x u.finish (j-3)) := by
  let z := frame x u.first
  let k := selected j (x j)
  let y := flip z k
  have e (i : Int) (a : i≠k) : y i=z i := by
    rw [show y=flip z k from rfl,flip,Courier.set,if_neg a]
  have f : y k=(!z k) := by simp [y,flip,Courier.set]
  have g := congrArg Bits.z (h.reread (y:=y)
    (fun i hi => e _ (by unfold k selected;split <;> omega)) m).2.2
  have r := congrArg Bits.z h.gate.later.send
  rw [←add,Nat.add_sub_of_le (show u.first≤u.finish by cases u <;> decide)] at r
  have c : z j=(!x j) := congrArg Bits.c h.gate.write
  have a : z (j-2)=(x (j-2) ^^ x j) := congrArg Bits.a h.gate.write
  have b : z (j-1)=(x (j-1) ^^ !x j) := congrArg Bits.b h.gate.write
  dsimp only [cells,Bits.send,Bits.read] at g r
  dsimp only
  refine ⟨?_,e,?_⟩
  · change y k=x k
    rw [f]
    unfold k selected
    split
    next q => simp [a,q]
    next q => simp [b,q]
  change frame y _ _=_
  rw [add,g,r,e _ (by unfold k selected;split <;> omega),e _ (by unfold k selected;split <;> omega)]
  change (z (j-3) ^^ (if z j then y (j-1) else y (j-2)))=
    (!(z (j-3) ^^ (if z j then z (j-1) else z (j-2))))
  rw [c]
  unfold k selected at f
  cases q : x j <;> simp [q] at f ⊢ <;> simp [f]

end Rule30.Quad.Wave
