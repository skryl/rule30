import Rule30.QueueVetoFrontSource

/-! The train itself supplies a genuine unit-stride clock.
Search for the rightmost difference over a fixed dyadic
interval. The proof of existence works for either leading
bit and needs no parity-dependent search bound. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

def budget (n t : Nat) := (crown n+2*↑t).toNat

variable (w : Word) (b : Bool)

def search (t : Nat) :=
  Odometer.first (Copper.changes (train w b) (crown w.length) t) (budget w.length t)

theorem moving (t : Nat) : ∀ i≥crown w.length, frame (train w b) t i=train w b i := by
  have h : ∀ i≥crown w.length, frame (train w b) 1 i=train w b i :=
    fun i l => (header w b).returns (k:=0) (by decide +kernel) _ (by omega)
  induction t with
  | zero => rw [Ruler.origin];exact fun i _ => rfl
  | succ t ih =>
    intro i l
    rw [Ruler.add,Ruler.same ih _ _ l,h _ l]

theorem changes (t : Nat) (p : 0<t) :
    frame (train w b) t (crown w.length-↑(search w b t))≠
      train w b (crown w.length-↑(search w b t)) := by
  intro q
  obtain ⟨_,r,g⟩ := Odometer.first_spec
    (Copper.changes (train w b) (crown w.length) t) (budget w.length t)
  have z : search w b t=budget w.length t := g (by
    change Copper.changes _ _ _ (search w b t)=false
    rw [Copper.changes,q,Bool.xor_self])
  have h : ∀ i≥ -2*(↑t:Int), frame (train w b) t i=train w b i := by
    intro i l
    by_cases u : crown w.length≤i
    · exact moving w b _ _ u
    have f : Copper.changes (train w b) (crown w.length) t (crown w.length-i).toNat=false := by
      by_cases v : i= -2*↑t
      · rw [show (crown w.length-i).toNat=search w b t by rw [z];unfold budget;omega,
          Copper.changes,q,Bool.xor_self]
      exact r _ (by change (crown w.length-i).toNat<search w b t;rw [z];unfold budget;omega)
    rw [Copper.changes,show crown w.length-↑(crown w.length-i).toNat=i by omega] at f
    exact (show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ f
  let s := lead (bit w b)
  have l : 0≤s := by unfold s lead;split <;> decide
  have m := Ruler.same h (ready w.length) (s-2*↑t) (by omega)
  rw [←Ruler.add,Nat.add_comm,Ruler.add,←pulse] at m
  have a : frame (pulse w b) t (s-2*↑t)=true := (advance (initial w b) t).1.2
  have d : pulse w b (s-2*↑t)=false := (initial w b).1 _ (by unfold s;omega)
  exact (by decide : true≠false) (a.symm.trans (m.trans d))

def ref : Clock where
  x := train w b
  d := crown w.length
  P := 1
  E := 0
  B j := search w b (1*2^j)
  H := moving w b 1
  L j := changes w b _ (by rw [Nat.one_mul];exact Nat.two_pow_pos _)

def pin := (ref w b).tap (rank w.length)
def half (n : Nat) := 2^rank n

theorem strict (j : Nat) : (ref w b).tap j+↑j<crown w.length := by
  induction j with
  | zero =>
    have a := ((ref w b).change 0).1
    have p : (ref w b).tap 0<crown w.length := by
      apply Int.lt_of_not_ge
      intro g
      exact a ((ref w b).fixed _ _ g)
    omega
  | succ j ih =>
    have := (ref w b).decrease j
    omega

theorem west : pin w b<0 := by
  have := strict w b (rank w.length)
  rw [(geometry _).2.2] at this
  unfold pin
  omega

theorem near : -2*↑(half w.length)≤pin w b := by
  let k := rank w.length
  let c := ref w b
  have a : c.distance k≤c.B k := (Odometer.first_spec (c.delta k) (c.B k)).1
  have e : c.B k=search w b (half w.length) := by
    change search w b (1*2^k)=_
    rw [Nat.one_mul];rfl
  have f : search w b (half w.length)≤budget w.length (half w.length) :=
    (Odometer.first_spec _ _).1
  rw [e] at a
  have d : pin w b=crown w.length-↑(c.distance k) := rfl
  have p := (geometry w.length).2.2
  unfold budget at f
  omega

theorem bounded : 0<reach (pin w b) ∧ reach (pin w b)≤half w.length := by
  have := near w b
  have := west w b
  unfold reach
  omega

end Rule30.QueueVeto.Frontier
