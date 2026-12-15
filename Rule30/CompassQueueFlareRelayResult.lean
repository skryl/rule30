import Rule30.CompassQueueFlareRelayRead

/-! Equal length inputs, the same stationary four cells at every tick,
and no upper bound on the number of unmarked launches or prior writes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open CTS (next)
open Prefix (alarm)

theorem ordinary (m : Nat) (b : Bool) (n : Nat) (i : Int) :
    (orbit m b).row n i=run (code.row (tape m b)) (depth m+4*n) (i+↑(4*n:Nat)) := by
  rw [run_add,arrivalRow]
  rfl

theorem promoted (m : Nat) :
    let c := orbit m true
    c.parse (c.row 3) 3 (copies (m+1))=true ∧
    c.Mark 3 1 (c.row 3) ∧ c.tap 4+↑(12:Nat)=48+104*↑(depth m) := by
  have a := exposed (8*depth m) m
  refine ⟨a.2.2.2,a.2.2.1,?_⟩
  dsimp only [orbit]
  rw [(taps ..).2]
  unfold site
  omega

theorem recurringRead (m i : Nat) :
    let c := orbit m false
    let s := state m (3*i+2)
    WritesPair s ∧ ∃ n≥3*i+2,
      (∃ j,j/3%3=2 ∧ c.parse (c.row n) j s.tape=true) ∧
      ¬c.Mark 3 1 (c.row n) ∧
      ∃ t,0<t ∧ c.RawMove [1,1,2] (c.row n) t ∧ readyAt m (3*i+2+1) (n+t) := by
  let c := orbit m false
  let s := state m (3*i+2)
  obtain ⟨n,l,a⟩ := recurring m (3*i+2)
  have p : WritesPair s := forever m i
  have q : ¬c.Mark 3 1 (c.row n) :=
    fun e => (live m _).2 ((c.mark (p:=target) a).mpr e)
  refine ⟨p,n,l,?_,q,activeMove a⟩
  obtain ⟨j,r,e⟩ := a
  have g : s.phase.val=2 := by
    have v : (if s.phase.val=2 then [false,true] else [true])=[false,true] := p.2
    split at v
    · assumption
    contradiction
  exact ⟨j,(congrArg Fin.val r).symm.trans g,(c.parsed e ..).mpr ⟨rfl,rfl⟩⟩

/-- The same two consecutive tap values occur in the silent branch.
Even that physical edge alone fails as a halt test. -/
theorem rejected (m : Nat) :
    let x := code.row (tape m false)
    run x (depth m+11) (47+104*↑(depth m))=true ∧
    run x (depth m+12) (48+104*↑(depth m))=false ∧
    ¬alarm.eventually x := by
  dsimp only
  rw [run_add,run_add,arrivalRow]
  have h := retained (8*depth m) (after m false)
  have a := h.run 11 9
  have b := h.run 12 9
  rw [Ruler.frame,payload,show site (8*depth m)+18+↑(9:Nat)+↑(11:Nat)=47+104*↑(depth m)
    by unfold site;omega] at a
  rw [Ruler.frame,payload,show site (8*depth m)+18+↑(9:Nat)+↑(12:Nat)=48+104*↑(depth m)
    by unfold site;omega] at b
  rw [a,b]
  exact ⟨by decide +kernel,by decide +kernel,suppressed m⟩

theorem firstContact (m : Nat) :
    firstLow (code.row (tape m true)) (site 0) (16+19*depth m) := by
  have a : Armed (code.row (tape m true)) (site 0) := by rw [placed];exact armed ..
  obtain ⟨j,h,e⟩ := ((a.time _).mp (firstHit m))
  rw [show 16+19*depth m=j by unfold flightTime at e;omega]
  exact h

theorem unbounded (m : Nat) :
    let t := depth m
    let seen := tape m true
    let loop := tape m false
    seen.length=loop.length ∧ seen.length=t+1 ∧
    (∀ b i,i≤m → WritesPair (atStep (tape m b) (3*i+2))) ∧
    (∀ u≤t,Active (atStep seen u)) ∧
    target.marked (atStep seen (t+1)) ∧ (atStep seen (t+1)).tape=copies (m+1) ∧
    (orbit m true).Mark 3 1 ((orbit m true).row 3) ∧
    firstLow (code.row seen) (site 0) (16+19*t) ∧ first (code.row seen) (205+209*t) ∧
    (∀ u,Active (atStep loop u)) ∧
    (∀ i, WritesPair (state m (3*i+2)) ∧ ∃ n≥3*i+2, readyAt m (3*i+2) n) ∧
    ¬alarm.eventually (code.row loop) :=
  ⟨(length m true).trans (length m false).symm,length ..,writes m,(generated m).1,
    (generated m).2.1,(generated m).2.2,(promoted m).2.1,firstContact m,firstHit m,
    endless m,fun i => ⟨forever m i,recurring m _⟩,suppressed m⟩

/-- The endpoint wiring is not a compiler for arbitrary binary tapes. -/
theorem alias :
    code.row [false,true,false,true]=code.row (tape 0 false) ∧
    Halts next target.marked (start [false,true,false,true]) ∧
    ¬alarm.eventually (code.row [false,true,false,true]) := by
  have e : code.row [false,true,false,true]=code.row (tape 0 false) := rfl
  exact ⟨e,⟨1,rfl,rfl⟩,by rw [e];exact suppressed 0⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
