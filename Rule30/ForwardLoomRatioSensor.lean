import Rule30.ForwardLoomRatioPhase

/-! Only chronological length selects the receiver. Apart from
the protective pairs, the entire pulse script is a single test. -/
namespace Rule30.SparseTag.Ratio
open ForwardLoom.Escort (Gate)
open ForwardLoom.Balance (Station)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Focus.Path (state elapsed seed)

variable (n : Nat) (b : Bool)

def gate : Gate where
  work := [some true]
  limit := 0
  ref := basis n
  address := address n
  age := age n

def station : Station where
  toGate := gate n
  reserve := Duel.budget (size n)
  fits := by
    obtain ⟨j,u,g⟩ := (due (raw n true)).mp ⟨_,marked n⟩
    have e : index n≤j := Nat.le_of_not_lt fun z => (path n _ z).2 g
    change (seed program).P*age n≤_
    rw [ageEq,Duel.budget,←length n true]
    exact Couple.bounded target (raw n true) (index n) (deadline (raw n true).length+3)
      (by omega)

def code := Station.code (fun w => station (scale w.length))
  (↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2)

def entry := launch 0 (raw n b)
def start := (station n).start (entry n b)
def edit := (station n).edited (entry n b)
def clock := (station n).clock (entry n b) (Focus.power
  (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded : code.row (raw n b)=start n b := by
  rw [code,Station.encoded]
  · rw [length,recovery];rfl
  rw [length,recovery]
  exact room _ _ (Focus.room (Rotor.Front.Pair.Compass.Queue.Fast.raw program)) (shift n)

private theorem ready (s : Station) (e : Nat) {r : Nat} (p : s.ref.P=2^r)
    (h : s.ref.Loaded program) : (s.clock e p).Loaded program :=
  (s.table e p _).trans h

private theorem known : (station n).ref.Loaded program := by
  change (basis n).Loaded program
  exact Focus.agedLoaded (seed program) (shift n) (Focus.literal program)

theorem loaded : (clock n b).Loaded program := by
  unfold clock
  exact ready _ _ _ (known n)

theorem moving (i : Nat) (h : Focus.Path.live program (raw n b) (i+1)) :
    let c := clock n b
    let u := elapsed program (raw n b) i
    let s := state program (raw n b) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
      ∃ t,0<t ∧ (∀ k,c.RawMove (shape program) (c.row u) k ↔ k=t) ∧
        u+t=elapsed program (raw n b) (i+1) ∧ c.State (CTS.next s) (u+t) :=
  Focus.Path.move (loaded n b) rfl h

theorem actual :
    let c := clock n b
    let t := (station n).ticks
    let r := (station n).point
    c.x=start n b ∧ c.tap (address n+1)+↑t=r ∧
    run c.x t r=c.row (age n) (c.tap (address n+1)) ∧
    (∀u≤t+Duel.budget (size n),¬detector.fires (run c.x u)) :=
  Station.actual (station n) (entry n b)
    (Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program))

theorem single (i : Int) :
    edit n b i≠run (start n b) (station n).ticks i ↔ i=(station n).point :=
  Station.changed ..

theorem received : (station n).sample (entry n b)=b := phase n b

theorem literal : (station n).sense=true := sense n

theorem pin : run (start n b) (station n).ticks (station n).point=b := by
  rw [start,Station.contact,received]

end Rule30.SparseTag.Ratio
