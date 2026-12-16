import Rule30.CopperPlug
import Rule30.CopperWitness

/-! The prepared sender is itself a legal infinite Queue
carrier. It retains the selected upper rays and recalibrates
the lower taps with a bounded search on a periodic tail. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open CTS (Program)
open Ruler (frame)

def changes (x : Row) (r : Int) (t i : Nat) :=
  frame x t (r-↑i) ^^ x (r-↑i)

def locate (x : Row) (r d : Int) (t : Nat) :=
  Odometer.first (changes x r t) (r-bottom d t).toNat

theorem found {x : Row} {d r : Int} {p t : Nat} (h : Lower x d p)
    (b : d≤r) (g : t%13≠0) :
    frame x t (r-↑(locate x r d t))≠x (r-↑(locate x r d t)) := by
  intro e
  have l := Odometer.first_spec (changes x r t) (r-bottom d t).toNat
  have a : changes x r t (locate x r d t)=false := by
    rw [changes,e,Bool.xor_self]
  have f := l.2.2 a
  apply slips h g
  intro i m n
  have z : changes x r t (r-i).toNat=false := by
    by_cases v : i=bottom d t
    · rw [v,←f]
      exact a
    exact l.2.1 _ (by omega)
  rw [changes,show r-↑(r-i).toNat=i by omega] at z
  exact (show ∀ p q : Bool, (p ^^ q)=false → p=q by decide) _ _ z

theorem dyadic (p : Program) (j : Nat) : (Queue.panel p).P*2^j%13≠0 := by
  have a (k : Nat) : 2^k%13≠0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  change 2*2^((Queue.data p).length+2-3)*2^4*2^j%13≠0
  rw [Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add]
  exact a _

theorem rewound {x : Row} {d : Int} {T p : Nat} (h : Lower (run x T) d p) :
    Lower x (d-41*↑T) p := by
  induction T generalizing d with
  | zero => simpa using h
  | succ T ih =>
    rw [show d-41*↑(T+1:Nat)=d-41-41*↑T by omega]
    exact ih (retreat h)

def carrier (p : Program) (k T : Nat) : Queue.Splice where
  q := Queue.panel p
  k := k
  E := 0
  u := plug ((Queue.panel p).stream 0) ((Queue.panel p).tap k) T
  B := let q := Queue.panel p
       let r := q.tap k
       fun j => locate (plug (q.stream 0) r T) r (port r T-41*↑T) (q.P*2^j)
  h := upper _ _ _ _
  L j := found (rewound (fit _ _ _).1.1) (by unfold port;omega) (dyadic p j)

theorem enabled (p : Program) (k T : Nat) :
    (carrier p k T).Enabled p := ⟨rfl,rfl⟩

end Rule30.Copper
