import Rule30.MovingReelBallotLine

/-!
The two incoming bits occupy actual cells before the decision.
Site 5 indicates a candidate. Site 3 is its value (zero on an
empty slot). Site 9 holds the incumbent at each return.
-/
namespace Rule30.MovingReel.Ballot
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (lit first)
open Cancel.Feedback.Cascade (Low Stamp Mount load)
open Gauge (base check pulse Shield Clear heard)
open Center.Reverse (word short)

def Pins (z : Row) (b : Option Bool) :=
  run z 132 5=b.isSome ∧ run z 132 3=b.getD false

variable {x y z : Row} {u v : Code} {b : Option Bool} {k : Nat}

theorem Marked.marker (a : Marked z y) : z 9=true := by
  have f := (by decide +kernel : ∀v : Fin 512,(Cancel.limit 6).testBit v.val=true →
    v.val.testBit 3=true) ⟨word z 6 9,short ..⟩ a.2
  dsimp only at f
  rw [Center.word_bit z 6 (by decide)] at f
  exact f

theorem putPin (b : Bool) : run (Gauge.wire b) 132 5=b ∧ run (Gauge.wire b) 132 3=b := by
  cases b
  · rw [Gauge.wire,if_neg (by decide),Gauge.phase,Gauge.phase];decide +kernel
  have f := Cancel.Feedback.trace 0 2 (t:=314+132) (d:=11) (by decide) (by decide)
  have p := f 3 (by decide)
  have q := f 5 (by decide)
  rw [show (19:Int)-↑(11:Nat)-↑(3:Nat)=5 by decide,Gauge.lowSignal] at p
  rw [show (19:Int)-↑(11:Nat)-↑(5:Nat)=3 by decide,Gauge.lowSignal] at q
  rw [Gauge.wire,if_pos rfl,Cancel.Feedback.Cascade.reference,←run_add,p,q]
  decide +kernel

theorem readPut (y : Row) (b : Bool) :
    run (Gauge.put b y) 132 5=b ∧ run (Gauge.put b y) 132 3=b := by
  rw [(mount b y).above (by decide),(mount b y).above (by decide)]
  exact putPin b

theorem Marked.readPut {b : Bool} (a : Marked z (Gauge.put b y)) :
    run z 132 5=b ∧ run z 132 3=b := by
  have m := Gauge.mounted a.1 a.2
  have g := Gauge.aligned a.2 (show 132≤143 by decide) b
  rw [m.above (by decide),m.above (by decide),g _ (by decide),g _ (by decide)]
  exact putPin b

theorem read (b : Option Bool) (y : Row) : Pins (push b y) b := by
  cases b with
  | none => exact readPut _ false
  | some b =>
    cases b
    · rw [Pins,push,shadow _ (by decide),shadow _ (by decide),Gauge.deliver]
      decide +kernel
    exact readPut _ true

theorem Marked.read (a : Marked z (push b y)) : Pins z b := by
  cases b with
  | none => exact Marked.readPut (b:=false) a
  | some b =>
    cases b
    · have p : Low z (load locked 143 y) := by
        intro j l;rw [a.1 j l,push,probe,if_pos l]
      have m := mounted a.2 p
      have f := (approach (low _) (high a.2)).1
      rw [Pins,m.above (by decide),m.above (by decide),f _ (by decide),f _ (by decide)]
      decide +kernel
    exact Marked.readPut (b:=true) a

theorem Marked.visit (a : Marked z (seed (u++v))) :
    Marked (run z (143*u.length)) (seed v) := by
  induction u generalizing z with
  | nil => exact a
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add]
    exact ih a.next.1

theorem later (u : Code) (b : Option Bool) (v : Code) :
    let z := run (seed (some true::(u++b::v))) (143+143*u.length)
    z 9=true ∧ Pins z b ∧ Marked (run z 143) (seed v) := by
  dsimp only
  rw [run_add]
  have a := (set (clear (u++b::v))).visit
  exact ⟨a.marker,Marked.read (b:=b) a,a.next.1⟩

theorem winner (b : Bool) (u : Code) : heard (seed (some b::u)) 163 (b=false) := by
  cases b
  · exact ⟨fun _=>wins _,fun h=>(h rfl).elim⟩
  have q : heard (run (seed (some true::u)) 143) 20 (true=false) :=
    ⟨fun h=>by contradiction,fun _=>(set (clear u)).quiet⟩
  exact q.shift (fun _ h=>quietSlot _ _ (by omega))

theorem reach (k : Nat) (u : Code) :
    run (seed (List.replicate k none++u)) (143*k)=seed u ∧
    ∀j<143*k,¬lit (run (seed (List.replicate k none++u)) j) := by
  induction k with
  | zero => exact ⟨rfl,by intro j w;omega⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,Nat.mul_succ,Nat.add_comm]
    let v := List.replicate k (none : Option Bool)++u
    have p : run (seed (none::v)) 143=seed v := blank (clear v)
    refine ⟨by rw [run_add,p];exact ih.1,?_⟩
    intro j l
    by_cases h : j<143
    · exact quietSlot false _ (by omega)
    rw [show j=143+(j-143) by omega,run_add,p]
    exact ih.2 _ (by omega)

theorem result (k : Nat) (b : Bool) (u : Code) :
    let z := seed (List.replicate k none++some b::u)
    let x := run z (143*k)
    x 9=false ∧ Pins x (some b) ∧ heard z (143*k+163) (b=false) := by
  have q := reach k (some b::u)
  dsimp only
  rw [q.1]
  refine ⟨?_,read _ _,Gauge.heard.shift ?_ q.2⟩
  · rw [clear _ _ (by decide),base,periodic];decide +kernel
  rw [q.1]
  exact winner b u

end Rule30.MovingReel.Ballot
