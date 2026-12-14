import Rule30.Crossing.EchoPulse

/-!
A diagnostic copy can replace either or both cells of a late result.
The next address receives the actual result. The control chooses the
right cell with positive polarity or the left cell with negative polarity.
Two addresses later the full fourteen-cell code is restored.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
open Packet Plan.Packed Routing Strip
open Double (change)

def selected (c : Bool) (x : Row) := if c then !(x 0) else x 4

def forward (c a b : Bool) := if c then a else !(a ^^ b)

def edit (x : Row) (l r : Bool) := change (second x) l r

def advance (x : Row) (l r : Bool) := atSite (front (edit x l r) 10) (-24)

theorem unchanged (x : Row) : advance x false false = terminal.turn x := by
  rw [advance,edit,Double.unchanged,second,←combine,Connect.turn_eq];rfl

theorem actual (c b : Bool) : forward c (!(c && b)) b = (b ^^ c) := by
  cases c <;> cases b <;> rfl

theorem uses (c a b l r : Bool) :
    forward c (a ^^ l) (b ^^ r) = (forward c a b ^^ l ^^ (!c && r)) := by
  cases c <;> cases a <;> cases b <;> cases l <;> cases r <;> rfl

variable {x : Row} {c b : Bool}

theorem Ready.selected (h : Ready x c b) : Echo.selected c (second x) = b := by
  rw [Echo.selected,h.late.1,h.late.2]
  cases c <;> cases b <;> rfl

theorem Ready.edit (h : Ready x c b) (l r : Bool) :
    pair (Echo.edit x l r) (!(c && b) ^^ l) (b ^^ r) := by
  simp [pair,Echo.edit,change,Switch.tap,h.late.1,h.late.2]

theorem Ready.kept (h : Ready x c b) (l r : Bool) :
    Same (advance x l r) ground 0 := by
  intro j hj
  apply Eq.trans _ (h.step.1 j hj)
  rw [←unchanged,advance,advance,atSite,atSite]
  apply light_cone
  intro i _ hi
  rw [Echo.edit,Echo.edit,Double.unchanged]
  exact (Double.same _ l r i (by omega)).symm

private def mask (l r : Bool) := (l.toNat <<< 24) ^^^ (r.toNat <<< 28)
private def beforeEdit (c b : Bool) (k : Nat) :=
  evolve (join 1 38 (join 1 24 terminal.bits (code c b)) k) 5
private def result (c b l r : Bool) (k : Nat) :=
  evolve (beforeEdit c b k ^^^ mask l r) 10
private def schedule (a : Nat) : List Bool :=
  if agree 14 a 0x086f then [false,true,true,false,false,true,true]
  else if agree 14 a 0x32fe || agree 14 a 0x05be then [false,false,true,true,true,false,true]
  else if agree 14 a 0x0e6f then [false,true,false,true,true,true,false]
  else [true,true,true,true,true]

private theorem schedule_time (a : Nat) : elapsed (schedule a) = 15 := by
  unfold schedule
  split
  · decide
  split
  · decide
  split <;> decide

private def valid (a : Nat) (c d : Bool) :=
  agree 6 a (Switch.packet (!c) c) &&
  ((if c then !((evolve a 5).testBit 0) else (evolve a 5).testBit 4) == d) &&
  check 14 (code c (d ^^ c)) 38 (join 1 24 terminal.bits a) (schedule a)

set_option maxHeartbeats 2000000 in
private theorem verified : ∀ c b l r : Bool, ∀ k : Fin 128,
    valid (result c b l r k.val) c (forward c (!(c && b) ^^ l) (b ^^ r)) = true := by
  decide +kernel

private theorem taps : ∀ l r : Bool, ∀ i : Fin 35, (mask l r).testBit i.val =
    ((decide (i.val=24) && l) ^^ (decide (i.val=28) && r)) := by decide +kernel

private theorem data (h : Ready x c b) (l r : Bool) :
    ∃ k : Fin 128, Has (advance x l r) 0 15 (result c b l r k.val) := by
  have p : Has x (-24) (24+14) (join 1 24 terminal.bits (code c b)) :=
    Has.append (present h.1) (by rw [show -(24:Int)+↑(24:Nat)=0 by omega];exact h.2)
  let f (i : Nat) := x (-24+↑(38:Nat)+i)
  have u : Has x (-24+↑(38:Nat)) 7 (pack f 7) := by
    intro i hi
    simp [pack_bit,hi,f]
  let k : Fin 128 := ⟨pack f 7,pack_lt _ _⟩
  have e : Has (edit x l r) (-24) 35 (beforeEdit c b k.val ^^^ mask l r) := by
    have q := (p.append u).after (m:=35) 5 (by decide)
    intro i hi
    rw [Nat.testBit_xor,taps _ _ ⟨i,hi⟩,beforeEdit]
    change ((evolve (join 1 (24+14) (join 1 24 terminal.bits (code c b)) (pack f 7)) 5).testBit i ^^ _) = _
    rw [q i hi,edit,change,Switch.tap,Switch.tap,second,front]
    simp [show -(24:Int)+↑(5:Nat)+↑i= -24+↑i+↑(5:Nat) by omega,
      show (-24+(i:Int)=0) ↔ i=24 by omega,show (-24+(i:Int)=4) ↔ i=28 by omega,
      Bool.xor_assoc]
    congr 1;omega
  refine ⟨k,?_⟩
  intro i hi
  rw [result,e.after (m:=15) 10 (by decide) i hi,advance,atSite,front]
  congr 1;omega

/-- With c set, the new left bit alone determines the next datum.
With c clear both cells participate. A flipped left bit always changes
the selected cell and every future datum. -/
theorem Ready.diagnostic (h : Ready x c b) (l r : Bool) :
    let y := advance x l r
    let d := forward c (!(c && b) ^^ l) (b ^^ r)
    Dock.Ready y (!c,c) ∧ Echo.selected c (second y) = d ∧
      Ready (terminal.turn y) c (d ^^ c) := by
  let y := advance x l r
  let d := forward c (!(c && b) ^^ l) (b ^^ r)
  obtain ⟨k,p⟩ := data h l r
  have z := verified c b l r k
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at z
  have a := h.kept l r
  refine ⟨⟨a,p.replace (by decide) z.1.1,h.ordinary.2.2⟩,?_,turn a,?_⟩
  · have q := p.after (m:=5) 5 (by decide)
    have m := z.1.2
    rw [q 0 (by decide),q 4 (by decide)] at m
    simp [Echo.selected,second,front] at m ⊢
    exact m
  rw [Connect.turn_eq]
  have w : Has y 0 14 (result c b l r k.val) := fun i hi => p i (by omega)
  exact moved (present a) w (schedule_time _) z.2

theorem Ready.permanent (h : Ready x c b) (l r : Bool) (k : Nat) :
    let d := b ^^ l ^^ (!c && r)
    Ready (shift (terminal.turn (advance x l r)) k) c (track c d k) := by
  have a := (h.diagnostic l r).2.2
  rw [uses,actual,show (((b ^^ c) ^^ l ^^ (!c && r)) ^^ c) =
    (b ^^ l ^^ (!c && r)) by cases b <;> cases c <;> cases l <;> cases r <;> rfl] at a
  exact a.all k

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
