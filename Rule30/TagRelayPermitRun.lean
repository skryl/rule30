import Rule30.TagRelayPermitTurn

/-! Compile an infinite program before choosing the seed word. In each
turn the western commands consume exactly one period of lower sites.
A single permit change preserves the entire future command stream. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open Routing.Op (LeftEq)

abbrev Script := Nat → Value
def maps (p : Script) : Feed := fun k => next (p k)

private def build (p : Script) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => circuit (p n) (build p (n+1) k)

def deck (p : Script) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def Ready (x : Row) (p : Script) (n : Nat) (i : Value) := Packet x (deck p n) i
def date (k : Nat) := period*k + 62231
def pin (x : Row) (k : Nat) := run x (date k) 3379
def change (x : Row) (k : Nat) (v : Bool) := Hub.replace (run x (date k)) 3379 v

variable {x y : Row} {i : Value} {j : Int} {p : Script} {n : Nat}

theorem same (a : Value) (l : j<0) (h : ∀b,j+69537≤b → b<0 → x b=y b) :
    circuit a x j=circuit a y j := by
  rw [circuit,circuit,Launch,Launch]
  apply batchSame send outgoing l
  intro r b _
  change j+19*↑(25:Nat)≤r at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q w
    apply batchSame land incoming w
    intro c d e
    change s+19*↑(7:Nat)≤c at d
    apply loadSame lead e
    rw [leadCost]
    intro k v m
    apply batchSame _ sendSafe m
    intro z f g
    change k+19*↑(10:Nat)≤z at f
    apply batchSame _ (receiveSafe _) g
    intro o t' z'
    change z+19*↑(10:Nat)≤o at t'
    apply loadSame (follow a) z'
    rw [followCost]
    intro r' b' c'
    exact h _ (by omega) c'
  rfl

private theorem stable (p : Script) (n a b : Nat) (j : Int)
    (l : j<0) (u : -j≤69537*↑a) (v : -j≤69537*↑b) :
    build p n a j=build p n b j := by
  induction a generalizing n b j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [build,build]
      exact same _ l (fun _ _ q => ih _ _ _ q (by omega) (by omega))

theorem installed (p : Script) (n : Nat) : LeftEq (deck p n) (circuit (p n) (deck p (n+1))) := by
  intro r l
  rw [deck,if_pos l,build]
  apply same _ l
  intro k h q
  rw [deck,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem initial (p : Script) (i : Value) : Ready (pack (deck p 0) i) p 0 i := Holly.packed _ _

theorem Ready.round (g : Ready x p n i) : Round x i (p n) (deck p (n+1)) :=
  ⟨g.base.trans (installed p n),g.word⟩

theorem Ready.advance (g : Ready x p n i) :
    Ready (run x period) p (n+1) (next (p n) i) := g.round.returns

theorem Ready.after (g : Ready x p n i) (k : Nat) :
    Ready (orbit x k) p (n+k) (state (maps p) n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Home.orbit,Nat.mul_succ,run_add,state]
    exact ih.advance

theorem Ready.contact (g : Ready x p n i) (k : Nat) :
    Contact (view (run x (date k)) 3372) (load (follow (p (n+k))) (deck p (n+k+1)))
      (short (p (n+k))) (state (maps p) n i k) (head (state (maps p) n i k)) := by
  rw [date,run_add]
  exact (g.after k).round.contact

theorem Ready.grant (g : Ready x p n i) (k : Nat) : pin x k=(!Home.orbit x k 4) := by
  have h := Packet.cells (g.after k)
  rw [pin,h.1]
  have e := (g.contact k).pin
  rwa [view,show (3372:Int)+7=3379 by decide] at e

theorem Ready.replace (g : Ready x p n i) (k : Nat) (b : Bool) :
    Contact (view (change x k b) 3372) (load (follow (p (n+k))) (deck p (n+k+1)))
      (short (p (n+k))) (state (maps p) n i k) b := by
  have h := (g.contact k).load b
  have e : Hub.replace (view (run x (date k)) 3372) 7 b=view (change x k b) 3372 := by
    funext t;rw [Hub.replace,view,change,view,Hub.replace]
    simp only [show (3372:Int)+t=3379 ↔ t=7 by omega]
  rwa [e] at h

theorem Ready.force (g : Ready x p n i) (k : Nat) (b : Bool) :
    Ready (run (change x k b) 7306) p (n+k+1)
      (write (p (n+k)) (state (maps p) n i k) b) :=
  discharge (g.replace k b)

def Repeated (p : Script) (n s : Nat) := 0<s ∧ ∀k,n≤k → p (k+s)=p k

theorem Repeated.same {s : Nat} (h : Repeated p n s) : deck p (n+s)=deck p n := by
  have a (m k : Nat) (l : n≤k) : build p (k+s) m=build p k m := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [build,build,h.2 k l,show k+s+1=k+1+s by omega,ih _ (by omega)]
  funext j
  rw [deck,deck,a _ n (by omega)]

end Rule30.TagRelay.Permit
