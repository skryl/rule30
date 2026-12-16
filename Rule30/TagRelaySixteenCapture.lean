import Rule30.TagRelaySixteenMatrix

/-! A common receiver for an arbitrary collection of delays on the
phase-93 lane. The face, elapsed ticks and western clock are shared.
Every successful branch returns an independently prescribed western
half-line together with its certified message. -/
namespace Rule30.TagRelay
open HiddenTile
open Ruler (frame)
open Rotor.Front.Pair.Compass (bit)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (pack pack_bit join update)
open Routing.Op (LeftEq)
open Fir (view)

structure Receiver where
  width : Nat
  ticks : Nat
  calm : Nat
  edges : Nat

namespace Receiver

def clock (r : Receiver) (t : Nat) := r.edges >>> (2*t)
def bottom (r : Receiver) (y : Row) :=
  Restart.under r.clock r.ticks r.ticks (view y (-↑r.ticks))

def cover (d : Nat) := pack
  (fun j => if j=2*d then false else bit (93+11*↑(9*d)+j)) (2*d+2)
def jam (r : Receiver) (d : Nat) := join 1 r.width (evolve r.calm (9*d)) (cover d)

def history (a c : Nat) : Nat → Bool
  | 0 => true
  | n+1 => agree 2 a c && history (update 1 a) (c >>> 2) n

def Calm (r : Receiver) (h : Nat) :=
  (∀t : Fin h,∀j : Fin 2,(evolve r.calm t.val).testBit (r.width+j.val)=
    bit (93+11*t.val+j.val)) ∧ history r.calm r.edges h=true

def Works (r : Receiver) (d w v : Nat) :=
  9*d≤r.ticks ∧ history (r.jam d) (r.clock (9*d)) (r.ticks-9*d)=true ∧
  ∃path : Nat,Sixteen.Ending.check w v (r.ticks-9*d) (r.width+(2*d+2))
    (r.jam d) 18446744073709551615 path=true

def Set (r : Receiver) (x : Row) (d : Nat) :=
  Transit.Contact x r.width d ∧ Has x 0 r.width r.calm

variable {x y : Row} {r : Receiver} {d w v h t : Nat}

private theorem edge {a c n : Nat} (e : history a c n=true) (l : t<n)
    (j : Nat) (p : j<2) : (evolve a t).testBit j=(c >>> (2*t)).testBit j := by
  induction n generalizing a c t with
  | zero => omega
  | succ n ih =>
    rw [history,Bool.and_eq_true] at e
    cases t with
    | zero =>
      have z := congrArg (fun k : Nat => k.testBit j) (beq_iff_eq.mp e.1)
      simpa [evolve,Nat.testBit_and,p] using z
    | succ t =>
      rw [evolve,ih e.2 (by omega),←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega]

private theorem Set.pre (s : r.Set x d) (b : r.Calm h) (z : 9*d≤h) (l : t≤9*d) :
    ∀j,0≤j → j<↑r.width → frame x t j=frame (Ivy.word r.calm) t j := by
  induction t with
  | zero =>
    intro j a u
    rw [Ruler.origin,Ruler.origin,Ivy.word,←show (↑j.toNat:Int)=j by omega]
    simpa only [Int.zero_add,show (↑j.toNat:Int).toNat=j.toNat by omega] using (s.2 j.toNat (by omega)).symm
  | succ t ih =>
    intro j a u
    have high (k : Int) (p : 0≤k) (q : k<↑r.width+2) :
        frame x t k=frame (Ivy.word r.calm) t k := by
      by_cases v : k<↑r.width
      · exact ih (by omega) _ p v
      let i := (k-r.width).toNat
      have e := b.1 ⟨t,by omega⟩ ⟨i,by unfold i;omega⟩
      dsimp only at e
      rw [s.1.1 t (by omega) _ (by omega) q,show k=↑(r.width+i:Nat) by unfold i;omega,
        Ivy.ideal,e]
      congr 1;omega
    rw [Ruler.add,Ruler.add (Ivy.word r.calm),Rotor.tick,Rotor.tick,
      high _ (by omega) (by omega),high _ (by omega) (by omega),high _ (by omega) (by omega)]

private theorem Set.waited (s : r.Set x d) (b : r.Calm h) (z : 9*d≤h) :
    Has (frame x (9*d)) 0 (r.width+(2*d+2)) (r.jam d) := by
  have f : Has (frame x (9*d)) 0 r.width (evolve r.calm (9*d)) := by
    intro k l
    rw [s.pre b z (Nat.le_refl _) _ (by omega) (by omega),Int.zero_add,Ivy.ideal]
  apply f.append
  intro k l
  rw [Int.zero_add,s.1.2 k l,cover,pack_bit,decide_eq_true l,Bool.true_and]

theorem Set.pairs (s : r.Set x d) (b : r.Calm h) (z : 9*d≤h)
    (hw : 2≤r.width) (c : r.Works d w v) (t : Nat) (lt : t<r.ticks) :
    Strip (frame x t) 0 2 (r.clock t) := by
  obtain ⟨l,u,path,p⟩ := c
  have g := (Sixteen.Ending.begin (s.waited b z)).advance p
  intro j q
  rw [Int.zero_add]
  by_cases early : t<9*d
  · rw [s.pre b z (by omega) _ (by omega) (by omega),Ivy.ideal]
    exact edge b.2 (by omega) j q
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  rw [e,Ruler.add,g.2 k (by omega) j q,edge u (by omega) j q,
    clock,clock,←Nat.shiftRight_add,Nat.mul_add]

theorem Set.receive (s : r.Set x d) (b : r.Calm h) (z : 9*d≤h)
    (hw : 2≤r.width) (c : r.Works d w v) (a : LeftEq x (r.bottom y)) :
    LeftEq (frame x r.ticks) y ∧ Has (frame x r.ticks) 0 w v := by
  have pairs := s.pairs b z hw c
  obtain ⟨l,_,path,p⟩ := c
  have g := (Sixteen.Ending.begin (s.waited b z)).advance p
  have lower := Restart.realized (x:=x) (t:=0) (d:=r.ticks) (j:=r.ticks) (c:=r.clock)
    (y:=view y (-↑r.ticks)) (by intro j q;rw [run];exact a _ (by omega)) (by
      intro t q
      rw [Nat.zero_add,show (r.ticks:Int)-↑r.ticks-↑(0:Nat)=0 by omega]
      exact pairs t q)
  constructor
  · intro j q
    rw [frame,←Nat.zero_add r.ticks,lower _ (by omega),view]
    congr 1;omega
  have f := g.1
  rwa [←Ruler.add,Nat.add_sub_of_le l] at f

end Receiver
end Rule30.TagRelay
