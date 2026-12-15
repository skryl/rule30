import Rule30.ForwardLoomBooksSource

/-! One raw Queue, with no leading-letter copy in the instructions.
The time parameter is shared by the two alternative leading frames. -/
namespace Rule30.SparseTag.Books
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed seed)

variable (xs : Line) (z : Nat) (b : Bool)

def gate : Gate where
  work := ForwardLoom.Books.word xs
  limit := ForwardLoom.Books.limit xs.length
  ref := Tuned.basis (size xs)
  address := Duel.address (size xs)
  age := z

def station : Station where
  toGate := gate xs z
  reserve := max (Duel.budget (size xs)) (gate xs z).ticks
  fits := Nat.le_max_right _ _

def entry := launch 0 (raw xs b)
def start := (station xs z).start (entry xs b)
def edit := (station xs z).edited (entry xs b)
def clock := (station xs z).clock (entry xs b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

def code (f : Line → Nat) := Station.code (fun w => station (decoder w) (f (decoder w)))
  (↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2)

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded (f : Line → Nat) :
    (code f).row (raw xs b)=start xs (f xs) b := by
  rw [code,Station.encoded]
  · rw [decoded];rfl
  rw [decoded]
  exact room _ _ (Focus.room (Rotor.Front.Pair.Compass.Queue.Fast.raw program))
    (Tuned.shift (size xs))

theorem loaded : (clock xs z b).Loaded program :=
  (Station.table _ _ _ _).trans (Focus.agedLoaded _ _ (Focus.literal _))

theorem moving (i : Nat) (h : Focus.Path.live program (raw xs b) (i+1)) :
    let c := clock xs z b
    let u := elapsed program (raw xs b) i
    let s := state program (raw xs b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ d,c.RawMove (shape program) (c.row u) d ↔ d=t) ∧
        u+t=elapsed program (raw xs b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded xs z b) rfl h

theorem contact :
    let c := clock xs z b
    let t := (gate xs z).ticks
    let r := (station xs z).point
    let a := Duel.address (size xs)
    c.x=start xs z b ∧ c.tap (a+1)+↑t=r ∧
    run c.x t r=c.row z (c.tap (a+1)) ∧
    (∀u≤t+(station xs z).reserve,¬detector.fires (run c.x u)) :=
  Station.actual (station xs z) (entry xs b)
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem single (i : Int) :
    edit xs z b i≠run (start xs z b) (gate xs z).ticks i ↔ i=(station xs z).point :=
  Station.changed ..

theorem choice :
    detector.eventually (start xs z b) ↔
      charge xs≠0 ∨ (gate xs z).answer (entry xs b)=true := by
  rw [start,Station.heard]
  exact ForwardLoom.Books.verdict xs _

theorem swapped :
    detector.eventually (edit xs z b) ↔
      charge xs≠0 ∨ (gate xs z).answer (entry xs b)=false := by
  rw [edit,Station.reversed,←Bool.not_eq_true']
  exact ForwardLoom.Books.verdict xs _

end Rule30.SparseTag.Books
