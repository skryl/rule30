import Rule30.ForwardLoomBobbinRelease
import Rule30.ForwardLoomBobbinScaleFlow

/-! Two distinct histories, determined by an X/Y suffix, read the
same program. Every packet restores either entering history in full.
Its output is one digit for the selected history and empty otherwise. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Switch
open HiddenTile.Ivy.Fifo (Word line)
open Action (act below)
set_option Elab.async false

def path (a : Bool) : Tape := if a then [1,0,1,1,2,2,2] else [1,0,2,2,2,2,2]
def arriving (a : Bool) : Tape := if a then [0,0,1,1,2,2,2] else [0,0,2,2,2,2,2]

def packet : Bool → Bool → Tape
  | false,true =>
    [1,1,1,1,2,2,2,1,1,1,2,2,1,1,1,2,1,1,2,0,2,1,1,1,2,2,1,2,2,2,2,1,1,1,2,2,2,2,1,0,
     0,2,1,2,1,1,1,2,1,1,2,2,2,1,1,1,2,2,2,2,1,1,0,2,1,1,1,2,1]
  | false,false =>
    [1,1,1,1,2,2,2,1,1,1,2,2,1,1,1,2,1,1,2,0,2,1,1,1,2,0,2,1,2,2,2,2,1,1,1,2,2,2,2,1,
     1,0,2,2,1,1,1,2,1]
  | true,true =>
    [1,1,1,1,2,2,2,1,1,1,2,2,1,1,1,2,1,1,2,0,2,1,1,1,2,2,1,2,2,2,1,2,2,1,1,1,2,1,1,2,
     2,1,1,1,2,0,0,0,2,2,2,1,1,0,2,1,1,1,2,2,2,0,2,1,1,2,1,1,2,1,1,2,1,1,1,2,2,2,2,1,
     1,2,1,1,1,2,1]
  | true,false =>
    [1,1,1,1,2,2,2,1,1,1,2,2,0,2,1,1,0,0,0,2,1,2,1,1,0,2,1,1,1,2,2,0,0,0,2,2,2,2,1,2,
     2,2,2,1,1,1,2,2,2,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,1,2,2,2,2,1,1,2,1,1,1,2,1]

def Passive (u : Tape) := ∀r∈u,r.val<3

def Holds (z u v : Tape) := act u z=z ∧ below u z=v

variable {z u v w y : Tape}

theorem Holds.append (p : Holds z u v) (q : Holds z w y) : Holds z (u++w) (v++y) := by
  rw [Holds,Action.append,Action.below.product,p.1,p.2,q.1,q.2]
  exact ⟨rfl,rfl⟩

theorem Passive.append (p : Passive u) (q : Passive w) : Passive (u++w) := by
  intro r h
  rcases List.mem_append.mp h with a|a
  · exact p r a
  exact q r a

theorem limits (a b : Bool) :
    Passive (packet a b) ∧ (packet a b).length≤87 := by
  have h : ∀x y, (packet x y).all (fun r => decide (r.val<3))=true ∧
      (packet x y).length≤87 := by decide +kernel
  obtain ⟨l,r⟩ := h a b
  simp only [List.all_eq_true,decide_eq_true_eq] at l
  exact ⟨l,r⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
theorem packetAt (a b x : Bool) :
    Holds (path a) (packet b x) (if a=b then middle [x] else []) := by
  apply Scale.pass.sound
  decide +revert +kernel

/-- A decoder for two entering histories and the two resulting cursors. -/
structure Decoder where
  path : Bool → Tape
  cursor : Bool → Digit
  packet : Bool → Bool → Tape
  cap : Nat
  limits (a b : Bool) : Passive (packet a b) ∧ (packet a b).length≤cap
  packetAt (a b x : Bool) :
    Holds (path a) (packet b x) (if a=b then middle [x] else [])

def Decoder.bank (d : Decoder) (b : Bool) (u : Word) := u.flatMap (d.packet b)

theorem Decoder.bankAt (d : Decoder) (a b : Bool) (u : Word) :
    Holds (d.path a) (d.bank b u) (if a=b then middle u else []) := by
  induction u with
  | nil =>
    rw [Decoder.bank,List.flatMap_nil,show middle []=[] from rfl,ite_self]
    refine ⟨Action.none _,?_⟩
    generalize d.path a=z
    induction z with
    | nil => rfl
    | cons p z ih => exact ih
  | cons x u ih =>
    have h := (d.packetAt a b x).append ih
    rw [Decoder.bank,List.flatMap_cons,←Decoder.bank]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at h
      exact h
    rw [if_neg e,if_neg e] at h
    exact h

theorem Decoder.bankSize (d : Decoder) (b : Bool) (u : Word) :
    Passive (d.bank b u) ∧ (d.bank b u).length≤d.cap*u.length := by
  induction u with
  | nil => exact ⟨by simp [Passive,Decoder.bank],Nat.zero_le _⟩
  | cons x u ih =>
    rw [Decoder.bank,List.flatMap_cons,←Decoder.bank,List.length_append,List.length_cons,
      Nat.mul_succ,Nat.add_comm _ d.cap]
    obtain ⟨p,h⟩ := d.limits b x
    exact ⟨p.append ih.1,Nat.add_le_add h ih.2⟩

def Decoder.program (d : Decoder) (s t : State) :=
  d.bank false (steer (d.cursor false) s.write s.ones) ++
    d.bank true (steer (d.cursor true) t.write t.ones)

def Decoder.bound (d : Decoder) (s t : State) := d.cap*(5*(s.ones.length+t.ones.length)+8)

theorem Decoder.codeSize (d : Decoder) (s t : State) :
    Passive (d.program s t) ∧ (d.program s t).length≤d.bound s t := by
  obtain ⟨p,x⟩ := d.bankSize false (steer (d.cursor false) s.write s.ones)
  obtain ⟨q,y⟩ := d.bankSize true (steer (d.cursor true) t.write t.ones)
  refine ⟨p.append q,?_⟩
  rw [Decoder.program,List.length_append,Decoder.bound]
  have l := Nat.add_le_add x y
  rw [←Nat.mul_add] at l
  refine Nat.le_trans l (Nat.mul_le_mul_left _ ?_)
  have := cost (d.cursor false) s.write s.ones
  have := cost (d.cursor true) t.write t.ones
  omega

theorem Decoder.select (d : Decoder) (s t : State) (b : Bool) :
    Holds (d.path b) (d.program s t) (Exact.key (d.cursor b) (if b then t else s)) := by
  have p := d.bankAt b false (steer (d.cursor false) s.write s.ones)
  have q := d.bankAt b true (steer (d.cursor true) t.write t.ones)
  have r := p.append q
  cases b
  · simpa only [Bool.false_eq_true,↓reduceIte,List.append_nil] using r
  exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Switch
