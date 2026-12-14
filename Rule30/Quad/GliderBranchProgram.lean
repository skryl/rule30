import Rule30.Quad.GliderBranchReceiver

/-! Alternate literal two-entry lookups and arithmetic segments.
The terminal zero test selects the next lookup, which can initialize
a new segment. Only the initial row is supplied. -/
namespace Rule30.Quad.Glider.Branch
open Ruler Packet
open Courier (Below)

abbrev Block := List Tally.Op

def layout (j : Int) (w : Block) : Row := fun i =>
  if i<j-994 then Tally.road (cards (Tally.program w)) 32 (i-(j-994))
  else header.testBit (i-(j-994)).toNat

def cut (j : Int) (w : Block) := edge j w.length
def stop (j : Int) (w : Block) (y : Row) :=
  arrange (cut j w) (baseTime w.length) (socket (cut j w-3) y)
def arithmetic (j : Int) (w : Block) (y : Row) :=
  Courier.paste (layout j w) (stop j w y) (cut j w)

def score (w : Block) (q : Bool) := (q.toNat : Int)+Tally.count (Tally.program w) w.length

inductive Op where
  | lookup (a b : Bool)
  | compare (w : Block)

def Op.output : Op → Bool → Bool
  | .lookup a b,q => Table.pick a b q
  | .compare w,q => score w q==0

def Op.valid : Op → Bool → Prop
  | .lookup _ _,_ => True
  | .compare w,q => 0≤score w q

def Op.width : Op → Nat
  | .lookup _ _ => 5506
  | .compare w => 6766+5048*w.length

def Op.ticks : Op → Nat
  | .lookup _ _ => 4228
  | .compare w => 5156+3864*w.length

def Op.place (j : Int) : Op → Row → Row
  | .lookup a b,y => Table.place (j-2753) (Table.table a b) (Table.place (j-5506) Table.track y)
  | .compare w,y => arithmetic j w y

abbrev Program := List Op

def load (j : Int) : Program → Row
  | [] => fun i => Table.left (i-j)
  | o::gs => o.place j (load (j-o.width) gs)

def output (q : Bool) : Program → Bool
  | [] => q
  | o::gs => output (o.output q) gs

def valid (q : Bool) : Program → Prop
  | [] => True
  | o::gs => o.valid q ∧ valid (o.output q) gs

def width : Program → Nat
  | [] => 0
  | o::gs => o.width+width gs

def ticks : Program → Nat
  | [] => 0
  | o::gs => o.ticks+ticks gs

structure Machine (x : Row) (j : Int) (q : Bool) (gs : Program) : Prop where
  port : Table.Port x j q
  lower : Below x (load j gs) j

variable {x y : Row} {j : Int} {q a b : Bool} {w : Block} {o : Op} {gs : Program}

def full (x : Row) (j : Int) (w : Block) := Courier.paste x (layout j w) j

theorem model (h : Below x (arithmetic j w y) j) (a : Table.Port x j q) :
    Entry (full x j w) j q (Tally.program w) ∧ ∀ k≥cut j w,x k=full x j w k := by
  let z := Courier.paste x (layout j w) j
  have f : Entry z j q (Tally.program w) := by
    constructor
    · intro i hi
      rw [show z=Courier.paste x (layout j w) j from rfl,Courier.paste,if_neg (by omega)]
      exact a i hi
    · intro i hi
      rw [show z=Courier.paste x (layout j w) j from rfl,Courier.paste,if_pos (by omega),
        layout,if_neg (by omega),show (j-994+↑i-(j-994)).toNat=i by omega]
    apply Tally.Bank.of_road
    intro k hk
    simp only [z,Courier.paste,if_pos (show k<j by omega),layout,if_pos hk]
  have equal : ∀ k≥cut j w,x k=z k := by
    intro k hk
    by_cases r : k<j
    · rw [h k r,arithmetic,Courier.paste,if_neg (by omega)]
      simp only [z,Courier.paste,if_pos r]
    simp only [z,Courier.paste,if_neg r]
  exact ⟨f,equal⟩

theorem signal (h : Below x (arithmetic j w y) j) (a : Table.Port x j q) (v : 0≤score w q) :
    Signal x (cut j w) (baseTime w.length) (score w q==0) := by
  obtain ⟨f,equal⟩ := model h a
  have c := f.compare (i:=w.length) (n:=(score w q).toNat) (by rw [Int.toNat_of_nonneg v];rfl)
  rw [show ((score w q).toNat==0)=(score w q==0) by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];omega] at c
  constructor
  · intro i hi k hk
    rw [same equal i _ (by omega)]
    exact c.quiet _ hi _ hk
  rw [Boundary,same equal _ _ (by omega),same equal _ _ (by omega)]
  exact c.test

theorem compare (h : Below x (arithmetic j w y) j) (a : Table.Port x j q) (v : 0≤score w q) :
    Table.Port (frame x (5156+3864*w.length)) (j-↑(6766+5048*w.length:Nat)) (score w q==0) ∧
    Below (frame x (5156+3864*w.length)) y (j-↑(6766+5048*w.length:Nat)) := by
  have g : Below x (stop j w y) (cut j w) := by
    intro i hi
    rw [h i (by unfold cut edge at hi;omega),arithmetic,Courier.paste,if_pos hi]
  rw [show 5156+3864*w.length=baseTime w.length+2474 by unfold baseTime;omega,
    show j-↑(6766+5048*w.length:Nat)=cut j w-3248 by unfold cut edge;omega]
  exact (signal h a v).route g

theorem lookup (h : Below x ((Op.lookup a b).place j y) j) (p : Table.Port x j q) :
    Table.Port (frame x 2114) (j-2753) (Table.pick a b q) ∧
    Below (frame x 2114) (Table.place (j-5506) Table.track y) (j-2753) := by
  apply Table.lookup
  · rw [Int.sub_add_cancel];exact h
  rw [Int.sub_add_cancel];exact p

theorem Op.go (h : Below x (o.place j y) j) (p : Table.Port x j q) (v : o.valid q) :
    Table.Port (frame x o.ticks) (j-o.width) (o.output q) ∧ Below (frame x o.ticks) y (j-o.width) := by
  cases o with
  | compare w => exact Branch.compare h p v
  | lookup a b =>
    obtain ⟨z,g⟩ := Branch.lookup h p
    rw [show j-2753=j-5506+2753 by omega] at z g
    rw [Op.ticks,show 4228=2114+2114 by decide,add]
    exact Table.transmit g z.signal

theorem Machine.step (h : Machine x j q (o::gs)) (v : o.valid q) :
    Machine (frame x o.ticks) (j-o.width) (o.output q) gs := by
  have e := h.lower
  rw [load] at e
  exact ⟨(o.go e h.port v).1,(o.go e h.port v).2⟩

theorem Machine.exec (h : Machine x j q gs) (v : valid q gs) :
    Table.Loop (frame x (ticks gs)) (j-width gs) (output q gs) := by
  induction gs generalizing x j q with
  | nil =>
    rw [ticks,origin,width,Int.natCast_zero,Int.sub_zero]
    exact ⟨h.port,Table.Tape.of_road h.lower⟩
  | cons o gs ih =>
    rw [valid] at v
    rw [ticks,width,add,output,show j-↑(o.width+width gs:Nat)=j-o.width-width gs by omega]
    exact ih (h.step v.1) v.2

theorem even (gs : Program) : ticks gs%2=0 := by
  induction gs with
  | nil => rfl
  | cons o gs ih => rw [ticks];cases o <;> rw [Op.ticks] <;> omega

end Rule30.Quad.Glider.Branch
