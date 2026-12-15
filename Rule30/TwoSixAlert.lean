import Rule30.TwoSixChainSwitch

/-!
A four-site stationary receiver for the serial decision. The
program supplies two candidate halt bits, independently of the
test inputs. The receiver is quiet at every tick before 13. At
13 it reports exactly the selected bit, and the choice reappears
with its guard for use by every subsequent digit.
-/
namespace Rule30.Two.Six.Chain.Alert
open Packet

def detector : Detector := ⟨0,[true,false,false,true],by decide⟩

def result (w : Nat) (i : Nat) : Prop :=
  ∀ k : Fin 4, w.testBit (i+k.val)=(9:Nat).testBit k.val

instance (w i : Nat) : Decidable (result w i) := by unfold result;infer_instance

def code (p : Pair) :=
  if p.1 then (if p.2 then 25235380 else 33133582)
  else (if p.2 then 32027479 else 33133439)

/-- The low site is at -19. Inputs at 6 and 7 feed the NOR at 6 on tick 1. -/
def word (p : Pair) (a b : Bool) :=
  code p + 2^25*a.toNat + 2^26*b.toNat + 2^27*(!a).toNat

def second (p : Pair) (a b c : Bool) :=
  (evolve (word p a b) 1) ^^^ (if c=(!(a || b)) then 0 else 2^24)

theorem ports (p : Pair) (a b : Bool) :
    let z := word p a b
    z.testBit 24=true ∧ z.testBit 25=a ∧ z.testBit 26=b ∧
      z.testBit 27=(!a) ∧ (evolve z 1).testBit 24=(!(a || b)) ∧ ¬result z 19 := by
  rcases p with ⟨u,v⟩
  decide +revert +kernel

set_option maxHeartbeats 2400000 in
theorem table (p : Pair) (a b c : Bool) (g : (a && b)=false) :
    let w := second p a b c
    (∀ i : Fin 12, ¬result (evolve w i.val) (18-i.val)) ∧
    (result (evolve w 12) 6 ↔ pick p c=true) ∧
    (evolve w 12).testBit 0=c ∧ (evolve w 12).testBit 1=true := by
  rcases p with ⟨u,v⟩
  decide +revert +kernel

variable {x y : Row} {p : Pair} {a b c : Bool} {n w t : Nat}

def Header (x : Row) (p : Pair) (a b : Bool) := Has x (-19) 36 (word p a b)

def Set (x y : Row) (c : Bool) := y 6=c ∧ ∀ i, i≠6 → y i=run x 1 i

theorem Header.answer (h : Header x p a b) : run x 1 6=(!(a || b)) :=
  (Has.after (m:=34) h 1 (by decide) 24 (by decide)).symm.trans (ports p a b).2.2.2.2.1

theorem Header.plain (h : Header x p a b) : Set x (run x 1) (!(a || b)) :=
  ⟨h.answer,fun _ _ => rfl⟩

theorem override (x : Row) (c : Bool) : Set x (replace (run x 1) 6 c) c :=
  ⟨if_pos rfl,fun _ ne => if_neg ne⟩

theorem Header.resume (h : Header x p a b) (u : Set x y c) : Has y (-18) 34 (second p a b c) := by
  intro i l
  rw [second,Nat.testBit_xor,Has.after (m:=34) h 1 (by decide) i l]
  by_cases e : i=24
  · subst i
    change (run x 1 6 ^^ _)=y 6
    rw [h.answer,u.1]
    cases c <;> cases a <;> cases b <;> decide
  rw [u.2 _ (by omega)]
  split
  · simp
  rw [Nat.testBit_two_pow]
  simp [e,Ne.symm e]

theorem observe {j : Int} {k : Nat} (h : Has x j n w) (hi : k+4≤n) (at0 : j+k=0) :
    detector.fires x ↔ result w k := by
  have f (i : Fin 4) :
      w.testBit (k+i.val)=(9:Nat).testBit i.val ↔
      x (detector.start+i.val)=detector.pattern.get i := by
    have e : ∀ r : Fin 4, (9:Nat).testBit r.val=detector.pattern.get r := by decide
    rw [h _ (by omega),e i,show j+↑(k+i.val:Nat)=detector.start+i.val by
      change j+↑(k+i.val:Nat)=0+i.val;omega]
  constructor
  · exact fun t i => (f i).mpr (t i)
  · exact fun t i => (f i).mp (t i)

theorem Header.dark (h : Header x p a b) : ¬detector.fires x :=
  fun e => (ports p a b).2.2.2.2.2 ((observe h (k:=19) (by decide) (by decide)).mp e)

theorem Header.report (h : Header x p a b) (g : (a && b)=false) (u : Set x y c)
    (t : Nat) (l : t≤12) :
    detector.fires (run y t) ↔ t=12 ∧ pick p c=true := by
  obtain ⟨q,r,_⟩ := table p a b c g
  have f := (h.resume u).after (m:=34-2*t) t (by omega)
  rw [observe f (k:=18-t) (by omega) (by omega)]
  by_cases e : t=12
  · subst t;exact r.trans (by simp)
  exact iff_of_false (q ⟨t,by omega⟩) (fun a => e a.1)

theorem Header.relay (h : Header x p a b) (g : (a && b)=false) (u : Set x y c) :
    run y 12 (-6)=c ∧ run y 12 (-5)=true := by
  have f := (h.resume u).after (m:=10) 12 (by decide)
  have d := (table p a b c g).2.2
  exact ⟨(f 0 (by decide)).symm.trans d.1,(f 1 (by decide)).symm.trans d.2⟩

end Rule30.Two.Six.Chain.Alert
