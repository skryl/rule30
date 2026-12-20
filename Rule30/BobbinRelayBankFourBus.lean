import Rule30.BobbinRelayBankFourBoard

/-!
One physical site per word bit. Each arriving bit crosses every
previous record intact while reading that record's independent datum.
All four combinations have simultaneous raw Boolean outputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
open Pulse
set_option Elab.async false

abbrev Word := Nat → Bool

def code (b : Bool) := if b then (0x19ae0300c0:Nat) else 0x19a60300c0
def act (b : Bool) (s : State) : State := (b,s.2)
def init (b : Bool) : State := (false,b)

theorem literal (b : Bool) (j : Fin 42) :
    (code b).testBit j.val = if j.val=27 then b else (code false).testBit j.val := by
  decide +revert +kernel

set_option maxRecDepth 4096 in
theorem transfer (b : Bool) (s : State) :
    sweep (code b) 42 (incoming s)=incoming (act b s) ∧
    sweep (code b) 42 idle=incoming (act b (init b)) := by
  rcases s with ⟨u,v⟩
  decide +revert +kernel

def tile (b : Bool) : Tile := ⟨42,code b,act b,init b,by decide,transfer b⟩

def assemble (w : Word) : Deck := fun i => tile (w i)
def port (i : Nat) := Deck.port (assemble (fun _ => false)) i
def site (i : Nat) := port i+27
def program (w : Word) := Deck.program (assemble w)
def feed (w : Word) := Deck.feed (assemble w)

theorem fixed (w : Word) (i : Nat) :
    Deck.port (assemble w) i=port i :=
  Deck.stable (assemble w) (assemble (fun _ => false)) (fun _ => rfl) _

theorem zero : port 0=3 := rfl

theorem sep (i : Nat) : port (i+1) = port i+42+6*(span i:Int) := rfl

theorem bound (i : Nat) : (i:Int)+3 ≤ port i :=
  (Deck.shape (assemble (fun _ => false)) i).2

theorem mono {i j : Nat} (h : i ≤ j) : port i ≤ port j :=
  Deck.mono (assemble (fun _ => false)) h

theorem strict {i j : Nat} (h : i < j) : port i+42 < port j := by
  have a := mono (show i+1 ≤ j by omega)
  rw [sep] at a
  have := long i
  omega

theorem away (w v : Word) {k : Nat} (tail : ∀ i ≥ k, w i=v i) (j : Int)
    (off : j < 3 ∨ port k ≤ j) : feed w j = feed v j := by
  apply (Deck.patch (assemble w) (assemble v) k (fun _ => rfl)
    (fun i hi => congrArg tile (tail i hi))).2
  rwa [fixed]

theorem load (w : Word) {i N : Nat} (hi : i < N) :
    program w N (site i) = w i := by
  have e := Deck.stone (assemble w) hi 27 (by change 27<42;decide)
  rw [fixed] at e
  exact e.trans (by simpa only [if_pos rfl] using literal (w i) ⟨27,by decide⟩)

theorem input (w : Word) (i : Nat) : feed w (site i) = w i := by
  have e := Deck.take (assemble w) (i+1) (site i)
  rw [fixed] at e
  exact (e (by unfold site; have := strict (show i<i+1 by omega);omega)).trans
    (load _ (Nat.lt_succ_self i))

theorem scan (w : Word) (i d : Nat) :
    Deck.scan (assemble w) i (d+1) = (w i,w (i+d)) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [Deck.scan.eq_2,if_neg (Nat.succ_ne_zero _),ih,
      show i+1+d=i+(d+1) by omega]
    rfl

def base (w : Word) (n : Nat) := program w (n+1)

theorem incomingAt (w : Word) {i n : Nat} (le : i ≤ n) :
    atRay (base w n) (date n) (port i) = incoming (w i,w n) := by
  have e := Deck.transfer (assemble w) n i (n-i) (by omega)
  rw [fixed,scan,Nat.add_sub_of_le le] at e
  exact e

/-- Five raw readings at one date, with the stored bit three ticks
later on the very ray that just received the new bit. -/
structure Pair (x : Row) (t : Nat) (i : Nat) (a b : Bool) : Prop where
  sent : cell x t (port i)=b
  onlyFirst : cell x t (port i-1)=(a && !b)
  nor : cell x t (port i-2)=(!(a || b))
  parity : cell x t (port i-3)=(a ^^ b)
  both : cell x t (port i-4)=(a && b)
  stored : cell x (t+3) (port i)=a

theorem table (a b : Bool) :
    let s := incoming (a,b)
    s.2.2.2.1=b ∧
    (sweep 0 1 s).2.2.2.1=(a && !b) ∧
    (sweep 0 2 s).2.2.2.1=(!(a || b)) ∧
    (sweep 0 3 s).2.2.2.1=(a ^^ b) ∧
    (sweep 0 4 s).2.2.2.1=(a && b) ∧ s.1.1=a := by
  decide +revert +kernel

theorem low {x : Row} {t : Nat} {j : Int} {s : Signal} (e : atRay x t j=s) :
    cell x t j=s.2.2.2.1 := by rw [← e];rfl

theorem high {x : Row} {t : Nat} {j : Int} {s : Signal} (e : atRay x t j=s) :
    cell x (t+3) j=s.1.1 := by rw [← e];rfl

theorem atBase (w : Word) {i n : Nat} (pos : 0 < i) (le : i ≤ n) :
    Pair (base w n) (date n) i (w i) (w n) := by
  have r := incomingAt w le
  have e (k : Nat) (h : k ≤ 4) :
      atRay (base w n) (date n) (port i-k)=sweep 0 k (incoming (w i,w n)) := by
    have empty (u : Nat) (l : u < k) :
        base w n (port i-k+u) = (0:Nat).testBit u := by
      cases i with
      | zero => omega
      | succ i =>
        have gap := sep i
        have := long i
        have d : Deck.port (assemble w) i + (assemble w i).width ≤ port (i+1)-k+u := by
          rw [fixed]
          change port i+↑(42:Nat) ≤ _
          omega
        have a := Deck.free (assemble w) (show i < n+1 by omega) _ d
        rw [fixed] at a
        simpa [base,program] using a (by omega)
    rw [show base w n=Deck.program (assemble w) (n+1) from rfl,
      sectionRun (Deck.return4 _ _) (by have := bound i;omega) empty,
      show port i-k+(k:Int)=port i by omega]
    exact congrArg (sweep 0 k) r
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := table (w i) (w n)
  exact ⟨(low r).trans h0,(low (e 1 (by decide))).trans h1,
    (low (e 2 (by decide))).trans h2,(low (e 3 (by decide))).trans h3,
    (low (e 4 (by decide))).trans h4,(high r).trans h5⟩

theorem tapBase (w : Word) (n : Nat) : cell (base w n) (date n) 3 = w n := by
  have m := incomingAt w (Nat.zero_le n)
  rw [zero] at m
  exact (low m).trans (table (w 0) (w n)).1

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Bus
