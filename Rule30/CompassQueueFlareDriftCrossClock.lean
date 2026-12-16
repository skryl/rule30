import Rule30.CompassQueueFlareDriftCrossWire

/-! The actual XOR contact launches exactly on the draining branch. On either equal input all ticks of site 2 follow the same clock forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Mill.Socket (load lhs rhs pinAt ready output received column deadline)

def empty (w : Word) := Halts CTS.next CTS.halted (CTS.initial Duet.table w)
def event (w : Word) (j : Nat) := CTS.halted (Scan.source w j)

theorem response (k : Nat) (a b : Bool) :
    let x := board k a b
    run x 15 (pinAt k)=(!(a ^^ b)) ∧
    (a≠b → Hit (trace x 2) (stamp k)) ∧
    (a=b → Quiet (trace x 2)) := by
  refine ⟨(Mill.Socket.ready k).opened.raw ..,?_,?_⟩
  · intro e
    rw [board,←Mill.Socket.direct]
    apply (Mill.Socket.ready k).opened.alarm
    cases a <;> cases b <;> first | contradiction | decide
  intro e
  subst b
  rw [board,←Mill.Socket.direct]
  apply (Mill.Socket.ready k).silent
  cases a <;> decide

theorem causal (k : Nat) (a b : Bool) :
    let y := Copy.flip (run (board k a b) 15) (pinAt k)
    let z := splice (trace (board k a b) 2) (trace y 2) 15
    (a=b → Hit z (stamp k)) ∧ (a≠b → Quiet z) := by
  constructor
  · intro e
    subst b
    apply (Mill.Socket.ready k).opened.alarm (z:=true) (a:=a) (b:=a) (c:=true)
    cases a <;> decide
  intro e
  apply (Mill.Socket.ready k).silent (z:=true) (a:=a) (b:=b) (c:=true)
  cases a <;> cases b <;> first | contradiction | decide

def Matched (x : Row) (w : Word) (k : Nat) :=
  ((∃t,double (trace x 2) t) ↔ empty w) ∧
  (empty w → First (event w) k ∧ First (double (trace x 2)) (stamp k)) ∧
  (¬empty w → Quiet (trace x 2) ∧ ∀j,¬event w j)

theorem aligned (r s t : Nat) (a b : Bool) :
    let w := input r s t a b
    Matched ((layout r s t).row w) w (dateAt r s t) := by
  dsimp only
  rw [wired]
  have u := response (dateAt r s t) a b
  have z : empty (input r s t a b) ↔ a≠b := classification ..
  by_cases h : a=b
  · subst b
    have f : ¬empty (input r s t a a) := fun e => (z.mp e) rfl
    have y := u.2.2 rfl
    exact ⟨iff_of_false (fun ⟨j,g⟩ => y.absent j g) f,fun e => False.elim (f e),
      fun _ => ⟨y,productive r s t a⟩⟩
  have f := z.mpr h
  have y := (u.2.1 h).first
  exact ⟨iff_of_true ⟨_,y.1⟩ f,fun _ => ⟨firstEmpty h ..,y⟩,fun e => False.elim (e f)⟩

def allowed (w : Word) := ∃n a b,w=input n n n a b

theorem intrinsic (h : allowed w) :
    Matched (uniform.row w) w (26*index w+16) := by
  obtain ⟨n,a,b,rfl⟩ := h
  have r := aligned n n n a b
  dsimp only at r
  rw [wired,show dateAt n n n=26*n+16 by unfold dateAt;omega] at r
  rw [fixed,show index (input n n n a b)=n by unfold index;rw [size];omega];exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
