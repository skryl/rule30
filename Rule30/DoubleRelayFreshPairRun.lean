import Rule30.DoubleRelayFreshPairPlan

/-!
Arbitrary independent choices of tests can be made again after
each older read and on every round. In all cases the physical
stream uses exactly the same command tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
open Serial (writeTime seenTime returnTime)
set_option Elab.async false

abbrev Schedule := Nat → Tests
def mask (s : Supply) (a : Schedule) (n : Nat) :=
  on (a (n/turns s.later)) s.later.length (n%turns s.later)
def state (s : Supply) (z : Bits) (a : Schedule) : Nat → Bits
  | 0 => z
  | k+1 => Admission.next (heldPair (a k) s.later.length (state s z a k) s.later.length)
def pair (s : Supply) (z : Bits) (a : Schedule) (k p : Nat) :=
  heldPair (a k) s.later.length (state s z a k) p
def out (s : Supply) (z : Bits) (a : Schedule) (k : Nat) :=
  pair s z a k s.later.length
def slot (s : Supply) (z : Bits) (a : Schedule) (k i : Nat) :=
  code (old s k) (save (a k) s.later.length (state s z a k) i) i
def answer (s : Supply) (z : Bits) (a : Schedule) (n : Nat) :=
  slot s z a (n/turns s.later) (n%turns s.later)
def trace (s : Supply) (z : Bits) (a : Schedule) :=
  film (input s z) (mask s a)

variable (s : Supply) (z : Bits) (a : Schedule)

theorem timed (k i : Nat) (u : i<turns s.later) :
    answer s z a (index s k i)=slot s z a k i := by
  rw [answer,(clock _ _ _ u).1,(clock _ _ _ u).2]

theorem allowed : Allowed (command s) (mask s a) := by
  intro n
  rw [mask,command]
  let k := n/turns s.later
  rw [←old_length s k]
  exact available _ _ _

theorem shift (k : Nat) :
    slot s z a k (turns s.later)=slot s z a (k+1) 0 := by
  rw [slot,stable _ _ _ _ (by unfold turns;omega)]
  have e := endAt (old s k) (heldPair (a k) s.later.length (state s z a k) s.later.length)
  rw [count] at e
  rw [e]
  rfl

theorem step (n : Nat) :
    transition (command s) (mask s a) n (answer s z a n)=answer s z a (n+1) := by
  let k := n/turns s.later
  let i := n%turns s.later
  have l : i<turns s.later := Nat.mod_lt _ (positive _)
  have e : n=index s k i := (Nat.div_add_mod n _).symm
  have u : i<turns (old s k) := by rwa [count]
  have g := advanced (old s k) (a k) (state s z a k) i u
  rw [old_length] at g
  rw [e,transition,command,mask,(clock _ _ _ l).1,(clock _ _ _ l).2,timed _ _ _ _ _ l]
  refine Eq.trans g ?_
  change slot s z a k (i+1)=_
  by_cases b : i+1<turns s.later
  · exact (timed s z a k (i+1) b).symm
  rw [show index s k i+1=index s (k+1) 0 by unfold index;rw [Nat.mul_succ];omega,
    timed _ _ _ _ _ (positive _),show i+1=turns s.later by omega,shift]

theorem proper : Proper (command s) (mask s a) (input s z) (answer s z a) := by
  refine valid ?_ (allowed s a) (step s z a)
  have f : answer s z a 0=pack z := by rw [answer,Nat.zero_mod,Nat.zero_div];rfl
  rw [f]
  exact Flow.start _ _

theorem written (n : Nat) :
    Gate s n (trace s z a (writeTime n)) (answer s z a n) :=
  (proper s z a).written _

theorem received (n : Nat) :
    Pent.read (trace s z a (returnTime n))=answer s z a n :=
  (proper s z a).received _

theorem common (w : Bits) (b : Schedule) (n : Nat) (j : Int) (l : j< -2) :
    trace s z a (returnTime n) j=trace s w b (returnTime n) j :=
  (proper s z a).shared (proper s w b) _ _ l

theorem events (q : State) (t : Nat) :
    (alarm q).fires (trace s z a t) ↔ ∃ n,t=seenTime n ∧ answer s z a n=q :=
  (proper s z a).events _ _

theorem idle (t : Nat) :
    trace s z (fun _ _ => (false,false)) t=run (input s z) t := by
  have f : mask s (fun _ _ => (false,false))=fun _ => false := by
    funext n
    simp [mask,on]
  rw [trace,f,ordinary]

theorem edits (t : Nat) (j : Int) :
    trace s z a (t+1) j≠Rule30.step (trace s z a t) j ↔
      j= -301 ∧ ∃ k i,i<turns s.later ∧ t+1=date (index s k i) ∧
        on (a k) s.later.length i=true := by
  rw [trace,oneCell]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,e,v⟩
    exact ⟨_,_,Nat.mod_lt _ (positive _),by rw [index,Nat.div_add_mod];exact e,v⟩
  rintro ⟨k,i,l,e,v⟩
  exact ⟨_,e,by rwa [mask,(clock _ _ _ l).1,(clock _ _ _ l).2]⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.PairEdit
