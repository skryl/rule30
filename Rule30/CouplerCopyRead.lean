import Rule30.CouplerCopyTime

/-! Every earlier copy reaches ordered, calibrated, literal physical
input pins on the *same* mounted run. The Queue parse holds forever. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

section
open GuardFork
variable (q : Socket) (v : Word) {k : Nat}

theorem ordered (h : k≤q.command) : q.ray≤q.clock.tap (k+1) := by
  rcases Nat.eq_or_lt_of_le h with rfl|a
  · exact Int.le_refl _
  exact Int.le_of_lt (q.clock.decreasing (Nat.succ_lt_succ a))

theorem aligned (h : k≤q.command) : (q.sender v).tap (k+1)=q.clock.tap (k+1) := by
  have a := ordered q h
  have z := q.clock.front (q.entry v) (k+1)
  rw [q.clock.add] at z
  exact ((q.sender v).change _).unique (GuardMeet.transfer z
    (fun i l => q.above v i (by omega)))

theorem literal {a : Bool} {w : Word} (h : k≤q.command) (u : live q.prog v k)
    (e : (state q.prog v k).tape=a::w) :
    run (q.encoding.row v) (q.time v k)
      ((q.sender v).tap (k+1)-q.station+↑(q.time v k))=a := by
  have d : age 0 v+q.strobe v k=age k (a::w) := by
    have z := (Queue.Binary.reaches (c:=q.sender v) rfl u).2.1
    rw [e] at z
    exact z
  rw [aligned q v h]
  change frame (q.encoding.row v) (q.time v k) (q.clock.tap (k+1)-q.station)=_
  rw [q.physical]
  have z : ∀i≥q.ray,q.seed v i=q.clock.row (q.entry v) i := q.above v
  change frame (q.seed v) (q.clock.P*q.strobe v k) _=_
  rw [Ruler.same z _ _ (ordered q h),←q.clock.add,Socket.entry,Nat.add_assoc,d,
    GuardMarch.phase,←Nat.add_assoc,q.clock.stride,Socket.bias,
    GuardBank.adjusted _ _ _ (by omega)]
  cases a <;> simp [Bool.toNat] <;> omega

end

variable (n : Nat) (b : Bool)

theorem interpreted (i : Nat) : (socket n).reads (input n b) i :=
  (socket n).genuine _ (alive n b i)

theorem continuous (i : Nat) :
    let q := socket n
    let v := input n b
    let c := q.sender v
    let u := q.strobe v i
    q.reads v i ∧ ∃ j, 0<j ∧ (∀ d,Move c (Queue.Fast.shape program) (c.row u) d ↔ d=j) ∧
      u+j=q.strobe v (i+1) ∧ Queue.Binary.State c (current n b (i+1)) (u+j) := by
  unfold current
  rw [successor]
  exact (socket n).advance _ (alive n b (i+1))

def data (i : Nat) := run (x n b) (time n b i) (pin n b i)

theorem observe {i : Nat} {a : Bool} {w : Word} (h : i≤command n)
    (e : (current n b i).tape=a::w) : data n b i=a :=
  literal (socket n) _ h (alive n b i) e

theorem selectedPin : pin n b (command n)=origin n := by
  let q := socket n
  have a := q.place
  have e := q.position
  have g : ray n b (command n)=q.ray := q.tap _
  rw [pin,date,g]
  change q.ray-q.station+↑q.tick=q.origin
  omega

def trace (m : Nat) : Word :=
  [data n false (visit m),data n false (visit m+1),data n false (visit m+2),
    data n false (visit m+3)]

theorem received (m : Nat) (h : m<dropped n) : trace n m=mark := by
  have a : visit m+3<command n := by rw [←selected];unfold visit;omega
  have e : (current n false (visit m)).tape=false::[true,true,false] := by
    rw [renewed];rfl
  have f : (current n false (visit m+1)).tape=true::[true,false] := by
    rw [move,renewed]
    rfl
  rw [trace,observe n false (by omega) e,observe n false (by omega) f,
    observe n false (by omega) (pending n m).1,
    observe n false (by omega) (pending n m).2.1]
  rfl

end Rule30.Coupler.Copy
