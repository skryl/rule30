import Rule30.BobbinRelayRailTwinQuartetPinSchedule

/-!
A binary slot can have any later clocked program. A fixed list
of ordinary operations may also be placed after each binary slot.
If the list lasts a multiple of fifteen ticks, every slot has the
same phase. The list can contain count updates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive.Slot
open RingScan Carry Shadow.Control Counter Growth Stream
open Op (swap turn)
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 2200

abbrev Code := Stream.Program
def putBit (b : Bool) (z : Code) := put (front b) (put back (prepend last z))

theorem logical (b : Bool) (z : Code) :
    deck (putBit b z) 0 0=(front b).slot (back.slot (load last (deck z 0 0))) := by
  rw [putBit,put_slot,put_slot,preload]

theorem raw (b : Bool) (z : Code) :
    deck (putBit b z) 0 6=block b (deck z 0 6) := by
  rw [putBit,last,prepend,prepend,prepend,prepend,prepend,
    put_raw,put_raw,put_raw,put_raw,put_raw,put_raw,block,
    show ((front b).time+6)%15=6 by cases b <;> rfl,
    show (back.time+6)%15=14 by rfl,
    show (swap.card.time+14)%15=14 by rfl,
    show (turn.card.time+14)%15=10 by rfl,
    show (swap.card.time+10)%15=10 by rfl,
    show (turn.card.time+10)%15=6 by rfl]
  rfl

theorem advance (b : Bool) (z : Code) :
    drop (deck (putBit b z) 0 6) 2626=deck z 0 6 := by
  rw [raw,block,show 2626=512+(1524+(60+(235+(60+235)))) by rfl,
    Rec.split,Rec.tail,Rec.split,Rec.tail,Rec.split,Rec.tail,Rec.split,Rec.tail,
    Rec.split,Rec.tail,Rec.tail]

theorem stage (b : Bool) (z : Code) (i : Nat) (l : i<2626) :
    deck (putBit b z) 0 6 i=if i=222 ∨ i=225 then b else block false (fun _=>false) i := by
  rw [raw]
  by_cases h : i<512
  · rw [block,block,Rec.concat,if_pos h,Rec.concat,if_pos h,stored _ _ h,stored _ _ h,
      wires,wires]
    split <;> rfl
  rw [if_neg (by omega)]
  unfold block
  simp only [Rec.concat,if_neg h,if_pos (show i-512-1524-60-235-60<235 by omega)]

theorem common (q : List Op) (u v : Code) (r : Nat) :
    ∀i<span q,deck (prepend q u) 0 r i=deck (prepend q v) 0 r i := by
  induction q generalizing r with
  | nil => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | cons g q ih =>
    intro i hi
    rw [prepend,prepend,put_raw,put_raw,Rec.concat,Rec.concat]
    split
    · rfl
    apply ih
    rw [span] at hi
    change i-g.span<span q
    have hg : g.card.span=g.span := rfl
    omega

def layer (q : List Op) (b : Bool) (z : Code) := putBit b (prepend q z)
def idle : Code := fun _=>swap.card
def template (q : List Op) := deck (layer q false idle) 0 6

theorem cell (q : List Op) (b : Bool) (z : Code) (i : Nat) (l : i<2626+span q) :
    deck (layer q b z) 0 6 i=if i=222 ∨ i=225 then b else template q i := by
  unfold template layer
  by_cases h : i<2626
  · rw [stage _ _ _ h,stage _ _ _ h]
    split <;> rfl
  rw [if_neg (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2626≤i by omega)
  change drop _ 2626 j=drop _ 2626 j
  rw [advance,advance]
  exact common _ _ _ _ _ (by omega)

theorem next (q : List Op) (b : Bool) (z : Code) (h : ticks q%15=0) :
    drop (deck (layer q b z) 0 6) (2626+span q)=deck z 0 6 := by
  rw [layer,Rec.split,advance,pre_after _ _ _ (by decide),show (ticks q+6)%15=6 by omega]

theorem early (q : List Op) (u v : Code) (m : Nat) (h : m<q.length) :
    prepend q u m=prepend q v m := by
  induction q generalizing m with
  | nil => simp at h
  | cons g q ih =>
    cases m with
    | zero => rfl
    | succ m => exact ih _ (by simpa using h)

theorem after (q : List Op) (u : Code) (m : Nat) : prepend q u (q.length+m)=u m := by
  induction q with
  | nil => simp [prepend]
  | cons g q ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

theorem first (q : List Op) (b : Bool) (u v : Code) (m : Nat) (h : m<6+q.length) :
    layer q b u m=layer q b v m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | m+6 => exact early q u v m (by omega)

theorem tail (q : List Op) (b : Bool) (u : Code) (m : Nat) :
    layer q b u (6+q.length+m)=u m := by
  rw [show 6+q.length+m=q.length+m+6 by omega]
  exact after q u m

def code (q : List Op) (f : Bits) (k m : Nat) :=
  layer q (f (k+m/(6+q.length))) idle (m%(6+q.length))

theorem unfold_code (q : List Op) (f : Bits) (k : Nat) :
    code q f k=layer q (f k) (code q f (k+1)) := by
  funext m
  by_cases h : m<6+q.length
  · rw [code,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_zero]
    exact first _ _ _ _ _ h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  have p : 0<6+q.length := by omega
  rw [tail,code,code,Nat.add_mod_left,Nat.add_div_left _ p,Nat.add_comm _ 1,←Nat.add_assoc]

def tape (q : List Op) (f : Bits) (k r : Nat) := deck (code q f k) 0 r

theorem encoded (q : List Op) (f : Bits) (k i : Nat) (l : i<2626+span q) :
    tape q f k 6 i=if i=222 ∨ i=225 then f k else template q i := by
  rw [tape,unfold_code]
  exact cell _ _ _ _ l

theorem later (q : List Op) (f : Bits) (k : Nat) (h : ticks q%15=0) :
    drop (tape q f k 6) (2626+span q)=tape q f (k+1) 6 := by
  rw [tape,unfold_code,next _ _ _ h]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive.Slot
