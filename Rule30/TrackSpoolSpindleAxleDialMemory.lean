import Rule30.TrackSpoolSpindleAxleDialAlarm

/-!
The right-moving memory of an edit is permanent. One intervention
suffices for all later returns. The original and altered traces each
contain every downstream operand, computed write and register.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Bank (Entry act eval)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6300

def Agree (x y : Row) (a : Int) := ∀i,a≤i → x i=y i
def period (L : Nat) (j : Int) := Pulse.delay L (-j).toNat
def Writes (x : Row) (j : Int) (b : Bool) (e : Entry) :=
  x (datum j)=e.2 ∧ frame x 816 (datum j)=e.2 ∧ frame x 821 (datum j)=update e b
def Trace (x : Row) (j : Int) (b : Bool) (w : List Entry) :=
  (∀p r,w=p++r → Bank.raw (frame x (span p.length)) (line j p.length)=eval p b) ∧
  (∀p e r,w=p++e::r → Writes (frame x (span p.length)) (line j p.length) (eval p b) e) ∧
  Bank.out (frame x (span w.length+Bank.endTime)) (lower j w)=eval w b
def Repeats (x : Row) (j : Int) (L : Nat) (b : Bool) (w : List Entry) :=
  ∀k,Trace (frame x (period L (lower j w)*k)) j b w

variable {x y : Row} {j z : Int} {L : Nat} {b : Bool} {w : List Entry} {e : Entry}

theorem recover (h : Pulse.Blank x ↑L) (j : Int) (t k : Nat) :
    Agree (frame x (t+period L j*k)) (frame x t) j := by
  intro i l
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Rule30.Pulse.periodic h _ _ i (by omega)).trans ih

theorem Agree.front (h : Agree y x z) (t : Nat) : Agree (frame y t) (frame x t) z :=
  Ruler.same h t

theorem Agree.store (h : Agree y x z) (l : z≤datum j) (v : Writes x j b e) :
    Writes y j b e := by
  rw [Writes,h _ l,h.front 816 _ l,h.front 821 _ l]
  exact v

theorem State.trace (s : State x j b w) (h : Agree y x (lower j w)) : Trace y j b w := by
  refine ⟨?_,?_,?_⟩
  · intro p r f
    subst w
    rw [Bank.raw,h.front _ _ (by
      unfold lower Bank.stop line width
      rw [List.length_append]
      omega)]
    exact (State.prefixRun (p:=p) (r:=r) s).signal
  · intro p e r f
    subst w
    exact (h.front _).store (by
      unfold lower Bank.stop line width datum place site
      rw [List.length_append,List.length_cons]
      omega) (State.prefixRun (p:=p) (r:=e::r) s).write
  rw [Bank.out,h.front _ _ (by omega)]
  exact Bank.outputBit s.out

theorem State.repeats (s : State x j b w) (h : Agree y x (lower j w))
    (r : Pulse.Blank y ↑L) : Repeats y j L b w := by
  intro k
  have c := recover r (lower j w) 0 k
  rw [Nat.zero_add,Ruler.origin] at c
  exact s.trace (fun i l => (c _ l).trans (h _ l))

def Retained (x : Row) (j : Int) (L : Nat) (b : Bool) (e : Entry) (w : List Entry) :=
  let z := frame x 821
  let y := alter z j
  Writes x j b e ∧ (∀i,i≠datum j → y i=z i) ∧
    (∀t,Rightmost (frame y t) (frame z t) (datum j)) ∧
    Repeats (frame z 931) (move j) L (act e b) w ∧
    Repeats (frame y 931) (move j) L (act (other e) b) w ∧
    ∀k,let t := period L (lower j (e::w))*k
       frame z t (datum j)=update e b ∧ frame y t (datum j)=(!update e b)

theorem retain (s : State x j b (e::w)) (h : Agree y x (lower j (e::w)))
    (r : Pulse.Blank y ↑L) (l : j<0) : Retained y j L b e w := by
  let z := frame y 821
  let a := alter z j
  have front (t : Nat) : Rightmost (frame a t) (frame z t) (datum j) := by
    apply Ruler.front
    refine ⟨?_,fun i l => if_neg (by omega)⟩
    simp [a,alter,HiddenTile.Cascade.set]
  have blank : Pulse.Blank z ↑L := Pulse.front r _
  have mb : Pulse.Blank a ↑L := by
    intro i g
    rw [show a=alter z j from rfl,alter,HiddenTile.Cascade.set,if_neg (by
      unfold datum site place;omega)]
    exact blank i g
  have d : lower j (e::w)≤datum j := by
    unfold lower line width datum place site Bank.stop
    rw [List.length_cons]
    omega
  have eq : lower j (e::w)=lower (move j) w := by
    unfold lower line width move Bank.stop
    rw [List.length_cons]
    omega
  have v := h.store d s.write
  refine ⟨v,fun _ o => if_neg o,front,?_,?_,?_⟩
  · apply s.step.repeats _ (Pulse.front blank 931)
    change Agree (frame (frame y 821) 931) (frame x 1752) (lower (move j) w)
    rw [←Ruler.add,←eq]
    exact h.front 1752
  · have u : Agree a (alter (frame x 821) j) (lower j (e::w)) := by
      intro i g
      unfold a alter z HiddenTile.Cascade.set
      rw [h.front _ _ g,h.front _ _ d]
    rw [eq] at u
    exact s.reread.repeats (u.front 931) (Pulse.front mb _)
  intro k
  have c := recover blank (lower j (e::w)) 0 k _ d
  have f := recover mb (lower j (e::w)) 0 k _ d
  rw [Nat.zero_add,Ruler.origin] at c f
  refine ⟨c.trans v.2.2,f.trans ?_⟩
  rw [show a=alter z j by rfl,alter,HiddenTile.Cascade.set,if_pos rfl]
  exact congrArg Bool.not v.2.2

end Rule30.TrackSpool.Spindle.Axle.Dial
