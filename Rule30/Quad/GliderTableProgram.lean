import Rule30.Quad.GliderTableRoad

/-! Install an arbitrary finite list of two-bit tables above
the unbounded recurring tape. The encoder consumes only the list.
It does not evaluate the selector or any future lookup. -/
namespace Rule30.Quad.Glider.Table
open Packet Ruler
open Courier (Below rewind)

def dummy (j : Int) (raw : Nat) : Row := fun i =>
  if i<j+2753 then raw.testBit (i-j).toNat else (mark false).testBit (i-(j+2753)).toNat

def place (j : Int) (raw : Nat) (y : Row) := rewind (dummy j raw) y j 2114

abbrev Program := List (Bool × Bool)

def compile (j : Int) : Program → Row
  | [] => fun i => left (i-j)
  | (a,b)::gs => place (j-2753) (table a b) (place (j-5506) track (compile (j-5506) gs))

def fold (q : Bool) : Program → Bool
  | [] => q
  | (a,b)::gs => fold (pick a b q) gs

structure Machine (x : Row) (j : Int) (q : Bool) (gs : Program) : Prop where
  port : Port x j q
  ready : Below x (compile j gs) j

variable {x y : Row} {j : Int} {raw : Nat} {a b q v : Bool} {gs : Program}

theorem installed (j : Int) (raw : Nat) (y : Row) :
    Has (place j raw y) j 2753 raw ∧ Port (place j raw y) (j+2753) false := by
  constructor
  · intro i hi
    rw [place,Courier.rewind_high _ _ _ _ _ (by omega),dummy,if_pos (by omega),
      show (j+↑i-j).toNat=i by omega]
  intro i hi
  rw [place,Courier.rewind_high _ _ _ _ _ (by omega),dummy,if_neg (by omega),
    show (j+2753+↑i-(j+2753)).toNat=i by omega]

theorem loaded (h : Below x (place j raw y) (j+2753)) : Has x j 2753 raw := by
  intro i hi
  rw [h _ (by omega)]
  exact (installed j raw y).1 _ hi

theorem lower (h : Below x (place j raw y) (j+2753)) (a : Stable x j 0 2114)
    (b : Stable (place j raw y) j 0 2114) :
    Below (frame x 2114) y j := by
  have k := a.equal b (h.mono (by omega))
  intro i hi
  exact (k _ hi).trans (Courier.rewind_low _ _ _ _ _ hi)

theorem transmit (h : Below x (place j track y) (j+2753)) (p : Signal x (j+2753) q v) :
    Port (frame x 2114) j v ∧ Below (frame x 2114) y j := by
  obtain ⟨a,b⟩ := carryOn (loaded h) p
  obtain ⟨w,r⟩ := installed j track y
  exact ⟨b,lower h a (carryOn w r.signal).1⟩

theorem lookup (h : Below x (place j (table a b) y) (j+2753)) (p : Port x (j+2753) q) :
    Port (frame x 2114) j (pick a b q) ∧ Below (frame x 2114) y j := by
  obtain ⟨e,k⟩ := cross (a:=a) (b:=b) (loaded h) p
  obtain ⟨w,r⟩ := installed j (table a b) y
  exact ⟨k,lower h e (cross (a:=a) (b:=b) w r).1⟩

theorem Machine.cell (h : Machine x j q ((a,b)::gs)) : Stored x (j-2753) a b := by
  have a := h.ready
  rw [compile] at a
  exact loaded (y:=place (j-5506) track (compile (j-5506) gs)) (by rw [Int.sub_add_cancel];exact a)

theorem Machine.handoff (h : Machine x j q ((a,b)::gs)) :
    let z := frame x 2114
    Port z (j-2753) (pick a b q) ∧ Below z (place (j-5506) track (compile (j-5506) gs)) (j-2753) := by
  apply lookup
  · rw [Int.sub_add_cancel]
    exact h.ready
  rw [Int.sub_add_cancel]
  exact h.port

theorem Machine.step (h : Machine x j q ((a,b)::gs)) :
    Machine (frame x 4228) (j-5506) (pick a b q) gs := by
  obtain ⟨p,r⟩ := h.handoff
  rw [show 4228=2114+2114 by decide,add]
  rw [show j-2753=j-5506+2753 by omega] at p r
  obtain ⟨b,e⟩ := transmit r p.signal
  exact ⟨b,e⟩

theorem Machine.replace (h : Machine x j q ((a,b)::gs)) (v : Bool) :
    Machine (frame (Courier.set (frame x 2114) (j-2748) v) 2114) (j-5506) v gs := by
  obtain ⟨p,r⟩ := h.handoff
  let k := j-5506
  have c := p.replace v
  rw [show j-2753+5=j-2748 by omega,show j-2753=k+2753 by unfold k;omega] at c
  obtain ⟨g,u⟩ := transmit (y:=compile k gs) (by
    intro i hi
    rw [Courier.set,if_neg (by unfold k at hi;omega)]
    exact r _ (by unfold k at hi;omega)) c
  exact ⟨g,u⟩

theorem Machine.append (pre : Program) (h : Machine x j q (pre++gs)) :
    Machine (frame x (4228*pre.length)) (j-5506*↑pre.length) (fold q pre) gs := by
  induction pre generalizing x j q with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.mul_zero,origin,
      Int.natCast_zero,Int.mul_zero,Int.sub_zero,fold] using h
  | cons g pre ih =>
    obtain ⟨a,b⟩ := g
    rw [List.cons_append] at h
    rw [List.length_cons,show 4228*(pre.length+1)=4228+4228*pre.length by omega,add,
      show j-5506*↑(pre.length+1:Nat)=j-5506-5506*↑pre.length by omega,fold]
    exact ih h.step

theorem Machine.finish (h : Machine x j q gs) :
    Loop (frame x (4228*gs.length)) (j-5506*↑gs.length) (fold q gs) := by
  have u := Machine.append (gs:=[]) gs (by rwa [List.append_nil] : Machine x j q (gs++[]))
  exact ⟨u.port,Tape.of_road u.ready⟩

end Rule30.Quad.Glider.Table
