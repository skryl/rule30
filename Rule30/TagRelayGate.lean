import Rule30.HiddenTileHollyPeriod
import Rule30.DoubleRelayGuardTile

/-! Feed a guarded relay result straight into the stationary Holly register.
Seven common spin commands consume the bit at 53. The next register
contains 111 or 101 in Holly's original queue coordinates. -/
namespace Rule30.TagRelay

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open Routing.Op (LeftEq readied)
open Recurrent (toggle)
open Rule30.Packet (Has evolve)
open Ivy.Bud (Stored check)

def select (q : Bool) : Value := if q then 1 else 3
def spins (n : Nat) := List.replicate n 327684
def wire (f : Feed) := batch (spins 7) (supply f 0)
def bus (f : Feed) : Row := fun i =>
  if i< -11 then wire f (i+11) else (920:Nat).testBit (i+11).toNat

structure Socket (x : Row) (f : Feed) (q : Bool) : Prop where
  low : LeftEq (view x 53) (bus f)
  bit : x 53=q
  guard : x 54=true

private def field (q : Bool) := 5016+2048*q.toNat

private def plan (q : Bool) : Two.Feedback.Control.Dense.Steps :=
  if q then [(12,"31333"),(11,"33331"),(10,"13333"),(12,"13333"),
    (11,"13333"),(11,"13333"), (12,"13333")]
  else [(14,"33313"),(12,"31333"),(11,"13333"),(14,"13333"),
    (15,"13333"),(14,"31333"),(15,"33133")]

variable {x y : Row} {f : Feed} {q : Bool}

theorem spin_safe : guard 327684=true := by
  have h := Holly.safe 0
  change (guard 327684 && true)=true at h
  simpa using h

set_option maxHeartbeats 3000000 in
private theorem transport (q : Bool) :
    check (width (entry (select q))) (data (entry (select q)))
      (spins 7) (plan q) 13 (field q)=true := by
  cases q <;> decide +kernel

private theorem Socket.stored (h : Socket x f q) :
    Stored (view x 42) (wire f) 13 (field q) := by
  constructor
  · intro i l
    have z := h.low (i-11) (by omega)
    rw [view,bus,if_pos (by omega),show 53+(i-11)=42+i by omega,
      show i-11+11=i by omega] at z
    exact z
  intro k l
  rw [view,Int.zero_add]
  by_cases b : k<11
  · have z := h.low (↑k-11) (by omega)
    rw [view,bus,if_neg (by omega),show (53:Int)+(↑k-11)=42+↑k by omega,
      show (↑k-11+11:Int).toNat=k by omega] at z
    rw [z]
    exact (by decide : ∀v : Bool,∀i : Fin 11,(field v).testBit i.val=
      (920:Nat).testBit i.val) q ⟨k,b⟩
  rcases (show k=11 ∨ k=12 by omega) with rfl|rfl
  · rw [show (42:Int)+↑(11:Nat)=53 by decide,h.bit];cases q <;> decide
  rw [show (42:Int)+↑(12:Nat)=54 by decide,h.guard];cases q <;> decide

set_option maxRecDepth 3000 in
theorem Socket.launch (h : Socket x f q) :
    Aligned (run x 91) f 0 (select q) := by
  have a : (spins 7).all Holly.guard=true := by simp [spins,spin_safe]
  have z := Holly.route (y:=supply f 0) a h.stored (transport q)
  have e : Recurrent.frame (view x 42) (spins 7).length=run x 91 := by
    funext i
    rw [Recurrent.frame,Fir.view_run,view,spins,List.length_replicate]
    congr 1 <;> omega
  rwa [e] at z

theorem Socket.flip (h : Socket x f q) : Socket (toggle x 53) f (!q) := by
  constructor
  · intro i l
    rw [view,toggle,if_neg (by omega)]
    exact h.low i l
  · simp [toggle,h.bit]
  · simpa [toggle] using h.guard

/-- Literal input region. The two free pins at 54 and 57 form a borrow. -/
def debit (a b : Bool) := (!a) && b
def payload (a b : Bool) := 155+256*a.toNat+2048*b.toNat
def raw (a b : Bool) := 219+256*payload a b
def base (f : Feed) : Row := fun i =>
  if i<48 then (command 327684).load (wire f) (i-48) else false

def seed (f : Feed) (a b : Bool) : Row := fun i =>
  if i<46 then run (base f) 9 i else (payload a b).testBit (i-46).toNat

structure Inputs (x : Row) (f : Feed) (a b : Bool) : Prop where
  low : ∀i,i<46 → x i=run (base f) 9 i
  pins : Has x 46 13 (payload a b)

variable {a b : Bool}

theorem ready (f : Feed) (a b : Bool) : Inputs (seed f a b) f a b := by
  constructor
  · intro i l;exact if_pos l
  intro k _
  rw [seed,if_neg (by omega),show (46+↑k-46:Int).toNat=k by omega]

private theorem stage (f : Feed) :
    Has (base f) 29 19 327684 ∧ LeftEq (view (run (base f) 13) 42) (wire f) := by
  have e : LeftEq (view (base f) 48) ((command 327684).load (wire f)) := by
    intro i l
    rw [view,base,if_pos (by omega),show 48+i-48=i by omega]
  obtain ⟨p,r⟩ := readied (shielded spin_safe) e
  constructor
  · intro k l
    have t := p k l
    change (327684:Nat).testBit k=view (base f) 48 (-19+↑k) at t
    rwa [view,show 48+(-19+↑k)=29+↑k by omega] at t
  intro i l
  have t := r i l
  change run (view (base f) 48) 13 (i+13-19)=_ at t
  rwa [Fir.view_run,view,show 48+(i+13-19)=42+i by omega] at t

private theorem patchPrefix (f : Feed) : Has (run (base f) 9) 38 8 219 := by
  have h : Has (base f) (29+↑(19:Nat)) 7 0 := by
    intro k l
    rw [base,if_neg (by omega),Nat.zero_testBit]
  have e := ((stage f).1.append h).after (m:=8) 9 (by decide)
  exact e.replace (by decide) (by decide)

theorem Inputs.raw (h : Inputs x f a b) : Has x 38 21 (TagRelay.raw a b) := by
  have l : Has x 38 8 219 := by
    intro k r
    rw [h.low _ (by omega)]
    exact patchPrefix f _ r
  exact (l.append (m:=13) h.pins).replace (by decide) (by cases a <;> cases b <;> decide)

theorem Inputs.gate (h : Inputs x f a b) :
    x 54=a ∧ x 57=b ∧ run x 1 54=(!a) ∧ run x 1 55=a ∧ run x 1 56=b ∧
    run x 2 55=(!debit a b) ∧ run x 3 54=(!debit a b) ∧ run x 3 55=true := by
  have v := h.raw
  have p := v.after (m:=19) 1 (by decide)
  have r := v.after (m:=17) 2 (by decide)
  have s := v.after (m:=15) 3 (by decide)
  refine ⟨(v 16 (by decide)).symm.trans ?_,(v 19 (by decide)).symm.trans ?_,
    (p 15 (by decide)).symm.trans ?_,(p 16 (by decide)).symm.trans ?_,
    (p 17 (by decide)).symm.trans ?_,(r 15 (by decide)).symm.trans ?_,
    (s 13 (by decide)).symm.trans ?_,(s 14 (by decide)).symm.trans ?_⟩ <;>
    cases a <;> cases b <;> decide

theorem Inputs.socket (h : Inputs x f a b) : Socket (run x 4) f (debit a b) := by
  have r : Has (run x 4) 42 13 (field (debit a b)) :=
    (h.raw.after (m:=13) 4 (by decide)).replace (by decide) (by cases a <;> cases b <;> decide)
  constructor
  · intro j l
    rw [view,bus]
    split
    · have a : run x 4 (53+j)=run (base f) 13 (53+j) := by
        rw [show 13=9+4 from rfl,run_add]
        apply light_cone
        intro k _ u
        exact h.low _ (by omega)
      rw [a,show 53+j=42+(j+11) by omega]
      exact (stage f).2 _ (by omega)
    rw [show 53+j=42+↑(j+11).toNat by omega,←r _ (by omega)]
    exact (by decide : ∀v : Bool,∀i : Fin 11,(field v).testBit i.val=
      (920:Nat).testBit i.val) _ ⟨(j+11).toNat,by omega⟩
  · exact (r 11 (by decide)).symm.trans (by cases a <;> cases b <;> decide)
  · exact (r 12 (by decide)).symm.trans (by cases a <;> cases b <;> decide)

theorem Inputs.launch (h : Inputs x f a b) :
    Aligned (run x 95) f 0 (select (debit a b)) := by
  rw [show 95=4+91 from rfl,run_add]
  exact h.socket.launch

end Rule30.TagRelay
