import Rule30.DoubleTapeThreeEdit
import Rule30.TwoFiveWrittenOrbit

/-!
An infinite alternation of stationary arithmetic and three-state
rotation. The trit visits all three values. One edited cell of a
written digit reverses every subsequent subtraction, including those
of different widths. Constant widths permit a periodic exterior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Orbit
open Two.Feedback Five.Written
open Five.Written.Pass (phase_flip)
open Recurrent (toggle)
open Rotor.Front.Pulse (eventuallyRepeats)
set_option Elab.async false
set_option maxRecDepth 4000

def prior (q : Bool) : State := if q then 0 else 2
def middle (q : Bool) : State := if q then 1 else 2
def test (s : Five.State) := decide (s=0)
def dispatch (s : Five.State) : State := if s=0 then 1 else 2

abbrev Schedule := Nat → Nat × Nat

def relay (n k : Nat) := Debit.tuned ⟨n,k,0,1,Nat.pow_pos (by decide)⟩
  Five.Device.skip test dispatch

def cmd (u : Schedule) (i : Nat) := relay (u i).1 (u i).2

def script (u : Schedule) : Cycle.Stream := fun j =>
  if j%2=0 then .debit (cmd u (j/2)) else .key 0

def input (u : Schedule) (q : Bool) := Cycle.input (script u) (prior q)
def period (u : Schedule) (i : Nat) := (cmd u i).period+404

def elapsed (u : Schedule) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => elapsed u i k + period u (i+k)

def Node (u : Schedule) (i : Nat) (x : Row) (q : Bool) :=
  Cycle.Ready (script u) (2*i) x (prior q)

structure Witness (p : Debit) (x : Row) (q : Bool) : Prop where
  trace : p.Trace x (prior q)
  site : x (-2)=(!q)
  trigger : p.launch x 0=q
  balance : Five.Stationary.value p.number.debit (p.launch x)+(!q).toNat=4^(p.number.k+2)
  borrow : p.cut x 78=false
  high : p.cut x 81=false
  low : p.cut x 84=q
  returned : Three.read (run x p.period)=middle q

theorem duration (n k : Nat) (room : 8*k≤381+12928*n) :
    (relay n k).period+404=7557+142208*n := by
  change 7153+142208*max n ((8*k+6*0-381+12927)/12928)+7*0+404=_
  rw [Nat.max_eq_left (by omega)]
  omega

theorem choice (u : Schedule) (i : Nat) (q : Bool) :
    (cmd u i).choose (prior q)=q := by
  change test (Cards.label (prior q))=q
  cases q <;> decide

theorem source (u : Schedule) (i : Nat) (q : Bool) :
    (cmd u i).source (prior q)=(!q) := by
  rw [Debit.source,choice,Operand.carry]
  change (!q && decide (0=0))=_
  simp

theorem dispatched (q : Bool) : dispatch (Packet.result 1 (!q))=middle q := by
  cases q <;> decide

theorem moved (u : Schedule) (i : Nat) (q : Bool) :
    (cmd u i).next (prior q)=middle q := by
  change dispatch (Packet.result 1 ((cmd u i).source (prior q)))=_
  rw [source,dispatched]

theorem rotated (q : Bool) : Three.next 0 (middle q)=prior (!q) := by
  cases q <;> decide

theorem start (u : Schedule) (q : Bool) : Node u 0 (input u q) q :=
  Cycle.start _ _

theorem one_cell (u : Schedule) (q : Bool) :
    input u (!q)=toggle (input u q) (-2) := by
  funext j
  by_cases e : j= -2
  · subst j
    cases q <;> simp [input,Cycle.input,toggle,Three.select,prior]
  cases q <;> simp [input,Cycle.input,toggle,Three.select,prior,e]

theorem even (u : Schedule) (i : Nat) : script u (2*i)=.debit (cmd u i) := by
  rw [script,if_pos (by omega),show 2*i/2=i by omega]

theorem odd (u : Schedule) (i : Nat) : script u (2*i+1)=.key 0 := by
  rw [script,if_neg (by omega)]

variable {u : Schedule} {i : Nat} {x : Row} {q : Bool}

theorem Node.prepared (h : Node u i x q) :
    Down x ((cmd u i).make (Cycle.tape (script u) (2*i+1))) := by
  have a := Cycle.Ready.prepared h
  rw [even] at a
  exact a

theorem Node.observe (h : Node u i x q) : Witness (cmd u i) x q := by
  obtain ⟨f,_,r⟩ := Debit.send h.prepared h.2
  rw [moved] at r
  have b : (cmd u i).launch x 0=q := by rw [f.trigger,f.command,choice]
  have hi : (cmd u i).number.hi=1 := rfl
  have lo : (cmd u i).number.lo=0 := rfl
  obtain ⟨o,j,k,_⟩ := Debit.sites h.prepared h.2 hi
  rw [source,Bool.not_not] at k
  refine ⟨f,?_,b,?_,o,j,k,r.readout⟩
  · have a := f.trit.now 0 (by unfold width;omega)
    exact a.trans (by cases q <;> decide)
  have v := Five.Stationary.write f.arithmetic.arithmetic
  have t : (cmd u i).number.debit.tile.exit ((cmd u i).launch x) 0=false := by
    change (cmd u i).number.returnRow _ 0=_
    rw [Debit.address,shift,Int.zero_add,o]
  rw [t,b,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at v
  change _=(cmd u i).number.packed at v
  rw [Operand.packed,hi,lo,show (1:Fin 4).val=1 by rfl,Nat.mul_one,Nat.zero_add] at v
  exact v

theorem turn (h : Cycle.Ready (script u) (2*i+1) x (middle q)) :
    Node u (i+1) (run x 404) (!q) := by
  have a := h.step.2
  rw [odd,Op.next,rotated] at a
  rw [Node,show 2*(i+1)=2*i+1+1 by omega]
  exact a

theorem Node.advance (h : Node u i x q) :
    Node u (i+1) (run x (period u i)) (!q) := by
  have a := (Cycle.Ready.step h).2
  rw [even,Op.next,moved] at a
  rw [period,Rule30.run_add]
  exact turn a

theorem Node.edited (h : Node u i x q) :
    Node u (i+1) (run (toggle ((cmd u i).cut x) 84) 1016) q := by
  have a := Debit.sensitive h.prepared h.2 (by rfl)
  dsimp only at a
  rw [source] at a
  change Cycle.Ready (script u) (2*i+1) _ (dispatch (Packet.result 1 (!(!q)))) at a
  rw [dispatched] at a
  have r := turn a
  rw [Bool.not_not,←Rule30.run_add] at r
  exact r

theorem Node.ongoing (h : Node u i x q) (k : Nat) :
    let y := run x (elapsed u i k)
    Node u (i+k) y (Pass.phase q k) ∧ Witness (cmd u (i+k)) y (Pass.phase q k) := by
  have live (n : Nat) : Node u (i+n) (run x (elapsed u i n)) (Pass.phase q n) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [elapsed,Rule30.run_add,←Nat.add_assoc,Pass.phase]
      exact ih.advance
  exact ⟨live k,(live k).observe⟩

private theorem unequal (q : Bool) {a b m : Nat}
    (h : a+(!(!q)).toNat=m) (g : b+(!q).toNat=m) : a≠b := by
  cases q <;> simp at h g <;> omega

private theorem different (q : Bool) {a b : Bool}
    (h : a=(!(!q))) (g : b=(!q)) : a≠b := by
  rw [h,g];cases q <;> decide

theorem Node.lasting (h : Node u i x q) (k : Nat) :
    let p := cmd u (i+1+k)
    let y := run (run x (period u i)) (elapsed u (i+1) k)
    let z := run (run (toggle ((cmd u i).cut x) 84) 1016) (elapsed u (i+1) k)
    Witness p y (!Pass.phase q k) ∧ Witness p z (Pass.phase q k) ∧ y (-2)≠z (-2) ∧
      Five.Stationary.value p.number.debit (p.launch y)≠
        Five.Stationary.value p.number.debit (p.launch z) := by
  have f := (h.advance.ongoing k).2
  rw [phase_flip] at f
  have g := (h.edited.ongoing k).2
  exact ⟨f,g,different _ f.site g.site,unequal _ f.balance g.balance⟩

theorem constant (count k : Nat) (q : Bool) :
    let u : Schedule := fun _ => (count,k)
    eventuallyRepeats (input u q) ∧
    ∀ i, Witness (relay count k) (run (input u q) (((relay count k).period+404)*i)) (Pass.phase q i) := by
  let u : Schedule := fun _ => (count,k)
  refine ⟨Cycle.periodic (script u) (prior q) 0 2 (by decide) ?_,?_⟩
  · intro j _
    unfold script
    rw [show (j+2)%2=j%2 by omega]
    rfl
  intro i
  have c : elapsed u 0 i=((relay count k).period+404)*i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [elapsed,ih,Nat.mul_succ];rfl
  have z := ((start u q).ongoing i).2
  rw [c] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Orbit
