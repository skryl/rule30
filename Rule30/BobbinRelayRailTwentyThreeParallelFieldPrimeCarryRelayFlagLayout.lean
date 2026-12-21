import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagPins

/-!
Finite initialization between fixed periodic backgrounds. The formula
instructions, compact count inputs and subsequent NOR operands share
a single positive literal projection. The size and time bounds are
linear in the expanded formula program and in both lists of operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Start (lookup)

variable {α : Type}

def data (a : α → Bool) (q : Plan α) : Tape := fun i => Positive.load a (lookup q i)
def wall (u : Tally.Program α) (p : Plan α) := boundary u p+length (age u p)+994
def left (u : Tally.Program α) (p q : Plan α) := wall u p+1092*q.length
def origin (u : Tally.Program α) (p : Plan α) := 120*(84+age u p)+718

def seed (a : α → Bool) (u : Tally.Program α) (p q : Plan α) :=
  build (source a u p) (age u p) (data a q)

def board (a : α → Bool) (u : Tally.Program α) (p q : Plan α) :=
  RingScan.row (steps (seed a u p q) 2)

theorem budget (u : Tally.Program α) (p q : Plan α) :
    left u p q≤16768+704780*Tally.work u+5786*p.length+1092*q.length ∧
    origin u p≤10918+457200*Tally.work u+3720*p.length := by
  obtain ⟨w,t,-⟩ := Tally.estimates (magnify u)
  have e := cost u
  unfold left wall origin length boundary age Stem.width Stem.fee
  omega

theorem negative (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (i : Nat) :
    board a u p q (-↑i)=steps (seed a u p q) 2 i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]

theorem literal (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat)
    (r : j<p.length) :
    board a u p q (-↑(Stem.width (magnify u)+(578*j+21):Nat))=Positive.load a (lookup p j) := by
  rw [negative,seed,build,card _ _ _ _ _ _ r (by decide),if_pos rfl]

theorem physical (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j i : Nat)
    (l : i<1092) :
    board a u p q (-↑(wall u p+(1092*j+i):Nat))=
      if i=521 then data a q j else Switch.load (Nor.record false) Switch.zero i := by
  rw [negative]
  have h := continuation (room u p) (shape a u p) (launch a u p) (data a q)
  exact (congrFun h (1092*j+i)).trans (Nor.Initial.atRecord _ _ _ l)

theorem input (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    board a u p q (-↑(wall u p+(1092*j+521):Nat))=Positive.load a (lookup q j) := by
  rw [physical _ _ _ _ _ _ (by decide),if_pos rfl]
  rfl

theorem east (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (z : Int) (h : 0<z) :
    board a u p q z=false := RingScan.blank _ _ h

theorem outside (a : α → Bool) (q : Plan α) (i : Nat) (h : q.length≤i) :
    data a q i=false := by
  rw [data,lookup,List.getElem?_eq_none h]
  rfl

theorem westSide (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (k : Nat) :
    board a u p q (-↑(left u p q+k:Nat))=Nor.Initial.wallpaper k := by
  rw [left,show wall u p+1092*q.length+k=
      wall u p+(1092*(q.length+k/1092)+k%1092) by omega,
    physical _ _ _ _ _ _ (by omega),outside _ _ _ (by omega),Nor.Initial.wallpaper]
  split
  · have z := Nor.Initial.single false (k%1092) (by omega)
    rw [if_pos (by assumption)] at z
    exact z.symm
  rfl

theorem wire (u : Tally.Program α) (p q : Plan α) (z : Int) :
    ∃v : Pin α,∀a,board a u p q z=Positive.load a v := by
  by_cases e : 0<z
  · exact ⟨.z,fun a => east a u p q z e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases g : wall u p≤i
  · let k := i-wall u p
    rw [show i=wall u p+(1092*(k/1092)+k%1092) by unfold k;omega]
    by_cases t : k%1092=521
    · exact ⟨lookup q (k/1092),fun a => by
        rw [physical _ _ _ _ _ _ (by omega),if_pos t];rfl⟩
    obtain ⟨b,d⟩ := constant (α:=α) (Switch.load (Nor.record false) Switch.zero (k%1092))
    exact ⟨b,fun a => by rw [physical _ _ _ _ _ _ (by omega),if_neg t];exact d a⟩
  by_cases h : i<boundary u p
  · obtain ⟨b,d⟩ := positive u p i h
    exact ⟨b,fun a => (negative _ _ _ _ _).trans (d _ _)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  obtain ⟨b,d⟩ := constant (α:=α) (constants (age u p) k)
  refine ⟨b,fun a => (negative _ _ _ _ _).trans ?_⟩
  exact (fixedCell (room u p) (depth u p) (shape a u p) (launch a u p)
    (data a q) (by unfold wall at g;omega)).trans (d a)

theorem projection (u : Tally.Program α) (p q : Plan α) :
    ∃v : Int → Pin α,∀a z,board a u p q z=Positive.load a (v z) :=
  ⟨fun z => Classical.choose (wire u p q z),
    fun a z => Classical.choose_spec (wire u p q z) a⟩

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
