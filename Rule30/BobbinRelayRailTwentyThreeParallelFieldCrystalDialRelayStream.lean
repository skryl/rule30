import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelaySum

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Without a shield each digit costs 189 rays and 120 ticks. The future
program suffix is prewound through earlier commands, so there is no
local two-input bound on this second preparation method. Every infinite
pair of input streams admits a single time-zero stock independent of
the launch carry.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder.Stream
open Adder Pair.Trio.Logic Store Flow Shield

abbrev Input := Nat → Bool × Bool

def feed (p : Input) (j : Nat) : Nat → Tape → Tape
  | 0,s => s
  | m+1,s => plate (p j).1 (p j).2 (feed p (j+1) m s)

def supply (p : Input) (j : Nat) : Tape := fun i => feed p j (i+1) empty i

variable {y : Tape}

theorem extend (a b : Bool) (e : ∀i<m,x i=y i) :
    ∀i<189+m,plate a b x i=plate a b y i := by
  obtain ⟨f,v,p,_,q⟩ := shape a b []
  have k (s : Tape) : plate a b s=f (Repeat.unscan v s) := q s
  intro i h
  rw [k,k]
  by_cases g : i<189
  · exact p.same _ _ i g
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  change drop (f _) 189 l=drop (f _) 189 l
  rw [p.endAt,p.endAt]
  exact Stage.Zero.Cycle.undo e v l (by omega)

theorem agree (p : Input) (j a b m : Nat) (x y : Tape) (u : m≤a) (v : m≤b) :
    ∀i<189*m,feed p j a x i=feed p j b y i := by
  induction m generalizing a b j with
  | zero => simp
  | succ m ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    rw [Nat.mul_succ,Nat.add_comm,feed,feed]
    exact extend _ _ (ih _ _ _ (by omega) (by omega))

theorem steady (p : Input) (j m : Nat) (s : Tape) :
    ∀i<189*m,supply p j i=feed p j m s i := by
  intro i l
  exact agree p j _ _ (min (i+1) m) _ _ (by omega) (by omega) i (by omega)

theorem unfolds (p : Input) (j : Nat) :
    supply p j=plate (p j).1 (p j).2 (supply p (j+1)) := by
  funext i
  rw [steady p j (i+2) empty i (by omega),feed]
  exact (extend _ _ (steady p (j+1) (i+1) empty) i (by omega)).symm

end RelayAdder.Stream

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
