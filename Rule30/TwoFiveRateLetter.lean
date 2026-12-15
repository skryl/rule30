import Rule30.TwoFiveRatePulse

/-!
A common 52-tick operation. All debit cases report zero at site −1
five ticks after launch. The conditional debit consumes its input
in either mode and changes parity only when the live rate is high.
-/
namespace Rule30.Two.Feedback.Five.Rate
open Control Recurrent Recurrent.Line Packet Routing Routing.Op Plan.Packed Wall

inductive Letter where
  | push | cross | both | extra | first | second
  deriving Repr, DecidableEq

def k₁ : Letter → Maps.Key
  | .push => 0
  | .cross => 6
  | .both => 5
  | .extra => 2
  | .first => 1
  | .second => 3

def k₂ : Letter → Maps.Key
  | .push => 0
  | .cross => 1
  | .both => 0
  | .extra => 1
  | .first => 3
  | .second => 1

def unit (l : Letter) := Device.keys [k₁ l,k₂ l]

def cue (b p : Bool) : State := if b then (if p then 0 else 1) else (if p then 4 else 3)

def tick (l : Letter) (s : State) :=
  (evolve (join 1 19 (Maps.first (k₁ l)) (packet s)) 5).testBit 13

theorem size (l : Letter) : (unit l).cost=4 := rfl

theorem cause (b p : Bool) :
    (unit .push).action (supply b)=supply b ∧
    (unit .cross).action (supply b)=cue b false ∧
    (unit .both).action (cue b p)=cue b (!p) ∧
    (unit .extra).action (cue b p)=cue b (p ^^ b) ∧
    ((unit .cross).action (cue b p)=0 ↔ p=false) := by decide +revert +kernel

theorem tests (b p : Bool) :
    tick .push (supply b)=false ∧ tick .cross (supply b)=true ∧
    tick .both (cue b p)=false ∧ tick .extra (cue b p)=(!b) ∧
    tick .cross (cue b p)=true := by decide +revert +kernel

theorem frozen (s : State) :
    (unit .first).action s=s ∧ (unit .second).action s=s ∧ (unit .push).action s=s := by
  decide +revert +kernel

theorem raw (b p : Bool) :
    (packet (supply b)).testBit 7=b ∧
    (packet (cue b p)).testBit 2=b ∧
    (packet (cue b p)).testBit 7=(b ^^ p) := by decide +revert +kernel

variable {v : Row} {k : Nat} {s : State} {f : Device} {l : Letter}

theorem Ready.front (a : Ready v k ((unit l).seq f) s) :
    Has v (origin ((unit l).seq f) k-19) 27 (join 1 19 (Maps.first (k₁ l)) (packet s)) := by
  obtain ⟨r,g,rfl⟩ := a.row
  let y := Dense.load f.tape (Seal.tape (Line.clock k stripe))
  have q := (unit l).safe
  change (Maps.first (k₁ l)::140453::Maps.first (k₂ l)::140453::[]).all Dense.safe=true at q
  rw [List.all_cons,Bool.and_eq_true] at q
  have u : LeftEq r ((Dense.cmd (Maps.first (k₁ l))).load
      (Dense.load [140453, Maps.first (k₂ l), 140453] y)) := g.split.1.base
  have w : Has r (-19) 19 (Maps.first (k₁ l)) := (readied (Dense.shielded q.1) u).1
  intro i hi
  rw [(w.append g.data) i hi,place,origin]
  congr 1
  omega

theorem Ready.read (a : Ready v k ((unit l).seq f) s) :
    run v 5 (origin ((unit l).seq f) k-1)=tick l s := by
  have q := a.front.after (m:=17) 5 (by decide)
  rw [tick,q 13 (by decide)]
  congr 1
  omega

theorem Ready.step (a : Ready v k ((unit l).seq f) s) :
    Ready (run v 52) k f ((unit l).action s) := a.next

end Rule30.Two.Feedback.Five.Rate
