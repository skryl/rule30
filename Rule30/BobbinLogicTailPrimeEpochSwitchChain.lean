import Rule30.BobbinLogicTailPrimeEpochCycleWords
import Rule30.TransitWakeCarry

/-!
Follow a single dyadic register up through increasing ranks. At rank
i the two writes are exactly the next control and the next operand.
After any given history of holds and flips every setting of the next
controls and an arbitrary finite higher word is still available.
The start time for witnessing a given history is existential.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Chain
open Ruler.Tapped.Flow (Bits Digital)
open EpochCycle (Digits)
open Transit.Wake (carry and_gate mask)

set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev Bank := Nat → Nat → Bool

def delay (i : Nat) := 2^i-1
def view (f : Bank) (i t j : Nat) := f (i+j) (t+delay i)
def changed (f : Bank) (i t : Nat) := view f i t 1 ^^ view f (i+1) t 0

/-- 'a' signs the single control, and the other three phase bits sign
    the AND in the second write. -/
structure Signs where
  a : Bool
  l : Bool
  r : Bool
  z : Bool

def Step (f : Bank) (i t : Nat) (s : Signs) :=
  let x := view f i t
  let y := view f (i+1) t
  changed f i t=(x 0 ^^ s.a) ∧
  y 0=(x 1 ^^ (x 0 ^^ s.a)) ∧
  y 1=(x 2 ^^ (s.z ^^ ((x 0 ^^ s.l) && (x 1 ^^ s.r))))

def Past (f : Bank) (i t : Nat) (u : Nat → Bool) := ∀j<i,changed f j t=u j
def Load (f : Bank) (i t m : Nat) (v : Nat → Bool) := ∀j<m,view f i t j=v j

variable {f : Bank}

theorem gap (i : Nat) : delay (i+1)=delay i+2^i := by
  have := Nat.two_pow_pos i
  rw [delay,delay,Nat.pow_succ]
  omega

/-- The control history *itself* is a dyadic register. -/
theorem decisions (h : Digits f) : Digits (changed f) := by
  intro i t
  unfold changed view
  rw [Nat.add_zero,gap,show t+2^i+delay i=t+(delay i+2^i) by omega,
    show t+2^i+(delay i+2^i)=t+delay i+2^(i+1) by rw [Nat.pow_succ];omega]
  exact (show ∀a b c : Bool,a≠c → (b ^^ a)≠(c ^^ b) by decide) _ _ _ (h (i+1) _)

private def sample (f : Bank) (i p : Nat) : Bits := fun q => view f i (p+2^i*q)

private theorem digital (h : Digits f) (i p : Nat) : Digital (sample f i p) := by
  intro j q
  unfold sample view
  rw [Nat.mul_add,←Nat.pow_add,
    show p+(2^i*q+2^(i+j))+delay i=p+2^i*q+delay i+2^(i+j) by omega]
  exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ (h _ _)

private theorem along (h : Digits f) (i p : Nat) :
    ∃s,∀q,Step f i (p+2^i*q) s := by
  have d := digital h i p
  obtain ⟨l,r,z,a⟩ := and_gate d
  refine ⟨⟨mask (sample f i p),l,r,z⟩,fun q => ?_⟩
  have c := carry d q
  specialize a q
  have next (j : Nat) : sample f i p (q+1) (j+1)=view f (i+1) (p+2^i*q) j := by
    unfold sample view
    rw [Nat.mul_succ,gap,show i+(j+1)=i+1+j by omega,
      show p+(2^i*q+2^i)+delay i=p+2^i*q+(delay i+2^i) by omega]
  rw [next 0,Bool.xor_assoc] at c
  rw [next 1] at a
  refine ⟨?_,c,a⟩
  rw [changed,c]
  exact (show ∀x y : Bool,(x ^^ (x ^^ y))=y by decide) _ _

private theorem phase (h : Digits f) (i : Nat) (u : Nat → Bool) :
    ∃p<2^i,∀t,Past f i t u ↔ t%2^i=p := by
  obtain ⟨p,l,e⟩ := (decisions h).find i (fun j => u j.val)
  refine ⟨p,l,fun t => ?_⟩
  have a := (decisions h).exact i t p
  rw [e,Nat.mod_eq_of_lt l,funext_iff] at a
  exact ⟨fun b => a.mp (fun j => b _ j.isLt),fun b j k => a.mpr b ⟨j,k⟩⟩

private def join (f : Bank) (i j t : Nat) :=
  if j<i then changed f j t else f j (t+delay i)

private theorem joined (h : Digits f) (i : Nat) : Digits (join f i) := by
  intro j t
  by_cases e : j<i
  · rw [join,join,if_pos e,if_pos e]
    exact decisions h j t
  rw [join,join,if_neg e,if_neg e,show t+2^j+delay i=t+delay i+2^j by omega]
  exact h j _

private theorem match_word (f : Bank) (i t m : Nat) (u v : Nat → Bool) :
    EpochCycle.read (join f i) (i+m) t =
      (fun j => if j.val<i then u j.val else v (j.val-i)) ↔ Past f i t u ∧ Load f i t m v := by
  constructor
  · intro e
    refine ⟨fun j l => ?_,fun j l => ?_⟩
    · have a := congrFun e ⟨j,by omega⟩
      simpa only [EpochCycle.read,join,if_pos l] using a
    have a := congrFun e ⟨i+j,by omega⟩
    simpa only [EpochCycle.read,join,if_neg (show ¬i+j<i by omega),
      Nat.add_sub_cancel_left,view] using a
  rintro ⟨a,b⟩
  funext j
  dsimp only [EpochCycle.read,join]
  split
  · exact a _ ‹_›
  have e := b (j.val-i) (by omega)
  rw [view,Nat.add_sub_of_le (by omega : i≤j.val)] at e
  exact e

/-- The signs are uniform after any specified history. Every next
    operand word occurs with that history once per full period. -/
def Live (f : Bank) :=
  ∀ (i : Nat) (u : Nat → Bool), ∃s,
    (∀t,Past f i t u → Step f i t s) ∧
    ∀ (m : Nat) (v : Nat → Bool),∃p<2^(i+m),∀t,
      Past f i t u ∧ Load f i t m v ↔ t%2^(i+m)=p

theorem live (h : Digits f) : Live f := by
  intro i u
  obtain ⟨p,_,e⟩ := phase h i u
  obtain ⟨s,g⟩ := along h i p
  refine ⟨s,fun t w => ?_,fun m v => ?_⟩
  · have a := g (t/2^i)
    rwa [←(e t).mp w,Nat.mod_add_div] at a
  have d := joined h i
  obtain ⟨q,l,a⟩ := d.find (i+m)
    (fun j => if j.val<i then u j.val else v (j.val-i))
  refine ⟨q,l,fun t => ?_⟩
  rw [←match_word,←a,d.exact,Nat.mod_eq_of_lt l]

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Chain
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
