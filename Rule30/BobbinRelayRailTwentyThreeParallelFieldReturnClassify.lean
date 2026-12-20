import Rule30.BobbinRelayRailTwentyThreeParallelFieldReturnLimit

/-!
An exact 28-state recognition test, scanning initial cells in ray
order. A word returns after two pulses with both pulses transmitted
exactly if the scan returns to state zero. In this case the field
is already a one-pulse record.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
open RingScan Carry
open Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open Ripple (history)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {u v : Trace} {l j i k : Nat} {b : Bool}

def Reads (x : Tape) : Nat → Index → Prop
  | 0,r => r=0
  | j+1,r => ∃s,Reads x j s ∧ route s (x j)=some r

theorem Reads.good {r : Index} (h : Reads x l r) :
    Rest history x l ∧ walk history x l=label r ∧
    Rest twice x l ∧ walk twice x l=doubled (label r) := by
  induction l generalizing r with
  | zero =>
    rw [Reads] at h
    subst r
    exact ⟨fun _ l => by omega,rfl,fun _ l => by omega,rfl⟩
  | succ j ih =>
    obtain ⟨s,g,e⟩ := h
    obtain ⟨a,f,d,q⟩ := ih g
    have w := forward _ _ _ e
    refine ⟨?_,by rw [walk,f,w.2],?_,by rw [walk,q,cross_twice w.1,w.2]⟩
    · intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with l|l
      · rw [l,output,f,w.1]
      exact a i l
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with l|l
    · have z : ∀s : Index,∀b : Bool,result (doubled (label s)) b=b := by decide +kernel
      rw [l,output,q,z]
    exact d i l

theorem read (h : Protected x l) (a : i≤l) :
    ∃r : Index, Reads x i r ∧ walk twice x i=doubled (label r) := by
  induction i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨r,p,q⟩ := ih (by omega)
    have f := h _ a
    rw [walk,q] at f
    obtain ⟨s,w⟩ := progress f
    have t := forward _ _ _ w
    exact ⟨s,⟨r,p,w⟩,by rw [walk,q,cross_twice t.1,t.2]⟩

theorem classify (w l : Nat) :
    Steady twice twice w l ↔ Reads w.testBit l 0 := by
  constructor
  · intro h
    have q : Protected w.testBit l := fun _ a => through (rest h) h.1 a _
    obtain ⟨r,p,g⟩ := read q (Nat.le_refl _)
    have f := p.good.2.1
    rw [(complete h).1] at f
    rwa [←unique r f.symm]
  intro h
  exact ⟨h.good.2.2.2,fun i => fill h.good.2.2.1 _ i.isLt⟩

theorem allLengths (w l : Nat) :
    Steady twice twice w l ↔ Steady history history w l := by
  refine ⟨complete,fun h => ?_⟩
  have z := h.still 2
  have c : walk twice w.testBit l=twice := by
    have a : ∀i≤l,walk twice w.testBit i=doubled (walk history w.testBit i) := by
      intro i v
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [walk,walk,ih (by omega),cross_twice (launch (rest h) v)]
    rw [a l (by omega),h.1]
    rfl
  exact ⟨c,fun i => z _ i.isLt⟩

theorem physical (h : Distance x i 2) (e : drop (steps x 24) i=drop x i) :
    drop (steps x 12) i=drop x i := by
  have v : Repeat.unscan twice (drop x i)=drop x i := by
    have p := congrArg (Repeat.unscan twice) e.symm
    rw [Repeat.before,show trace _ _ _=twice from h,Repeat.unpacked] at p
    exact p
  exact (Distance.split (i:=1) (j:=1) h).1.stock rfl (infinite v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
