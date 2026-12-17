import Rule30.PentaTollSwiftBootSoloBounce

/-! Two physical realizations of the same three-contact rule. With
the complemented pickup, both contacts needed to report a reversal
are high readings at site 3. Neither realization writes to the row. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def input (inv b : Bool) := if inv then !b else b
def station (inv : Bool) : Phase := ⟨fun q b=>!q || input inv b⟩
def observe (inv : Bool) (x : Row) : Trace where
  pickup j := input inv (seen x j)
  low j := if inv then run x (69537*j+345) 3 else Down.low x j
  high j := if inv then run x (69537*j+347) 4 else Down.high x j
  zero j := if inv then run x (69537*j+347) 3 else Down.zero x j

theorem register (inv : Bool) (x : Row) (j : Nat) :
    phase (observe inv x) j=(station inv).phase x j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,ih];rfl

theorem bits (a b : Bool) :
    (evolve (Key.burst.packed (a,b)) 1).testBit 21=b ∧
    (evolve (Key.burst.packed (a,b)) 3).testBit 20=(a && !b) ∧
    (evolve (Key.burst.packed (a,b)) 3).testBit 19=(!a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem meter {x y : Row} {a b : Bool}
    (v : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (a,b))) :
    run x 1 3=b ∧ run x 3 4=(a && !b) ∧ run x 3 3=(!a && b) := by
  have r := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) v.base
  have t : Has x (-19) 19 Key.burst.code := r.1
  have s := t.append (m:=8) v.data
  have h := s.after (m:=25) 1 (by decide)
  have g := s.after (m:=21) 3 (by decide)
  exact ⟨(h 21 (by decide)).symm.trans (bits a b).1,
    (g 20 (by decide)).symm.trans (bits a b).2.1,(g 19 (by decide)).symm.trans (bits a b).2.2⟩

theorem live (inv a : Bool) (w : List Bool) :
    Live (observe inv ((station inv).raw a w)) := by
  intro j
  let x := (station inv).raw a w
  let p := station inv
  have r : Five.Held (run x (69537*j+344)) (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (gate (Eye.flight p.tape))))
      (Key.burst.addr (p.phase x j,seen x j)) := p.packet a w j
  rw [Key.list,Five.Device.tape_append] at r
  rw [register]
  cases inv with
  | false =>
    have f := Down.meter r
    rw [←run_add,←run_add,show 69537*j+344+1=69537*j+345 by omega,
      show 69537*j+344+4=69537*j+348 by omega] at f
    simp only [observe,input,Bool.false_eq_true,if_false,Down.low,Down.high,Down.zero]
    exact f
  | true =>
    have f := meter r
    rw [←run_add,←run_add,show 69537*j+344+1=69537*j+345 by omega,
      show 69537*j+344+3=69537*j+347 by omega] at f
    simp only [observe,input,if_true,Bool.not_not]
    exact f

def reportBits (inv : Bool) (x : Row) :=
  (if inv then run x 347 3 else run x 348 3) &&
    (if inv then run x (69537+345) 3 else run x (69537+344) 2)

theorem contacts (inv : Bool) (x : Row) (j : Nat) :
    reportBits inv (run x (69537*j))=alarm (observe inv x) j := by
  simp only [reportBits,alarm,observe,Down.zero,Down.low,←run_add,Nat.mul_succ,←Nat.add_assoc]

def reportAt (inv : Bool) (x : Row) := Sync.clock x ∧ reportBits inv x=true

theorem report_iff (inv a : Bool) (w : List Bool) (t : Nat) :
    let x := (station inv).raw a w
    reportAt inv (run x t) ↔ ∃j,t=69537*j ∧ alarm (observe inv x) j=true := by
  dsimp only
  rw [reportAt,(station inv).installed,Sync.dates]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    rw [contacts] at h
    exact ⟨j,rfl,h⟩
  rintro ⟨j,rfl,h⟩
  rw [contacts]
  exact ⟨⟨j,rfl⟩,h⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
