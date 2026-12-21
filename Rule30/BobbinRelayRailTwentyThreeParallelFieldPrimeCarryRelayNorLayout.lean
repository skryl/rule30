import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorInput

/-!
One physical input site per command record. All locations in the initial
row are constants or positive literal copies. The fixed 1092-cell periodic
supply begins after the last input, irrespective of the assignment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Initial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Positive (Plan Pin)
open Command.Start (lookup)
open Switch (load_early load_late load_append span_bit)

variable {α : Type}

private def lead := latch++(word++[2])
private def tail : List Tile := [0,1,2,1,2]++(rear++finish)

theorem single (d : Bool) (i : Nat) (l : i<1092) :
    Switch.load (record d) Switch.zero i=
      if i=521 then d else Switch.load (record false) Switch.zero i := by
  have shape (b : Bool) : record b=lead++(Switch.bit (!b)++tail) := by cases b <;> rfl
  have m : span lead=514 := by rfl
  simp only [shape,load_append]
  by_cases e : i<514
  · rw [if_neg (by omega)]
    exact load_early _ _ _ _ (by omega)
  rw [load_late lead _ i (by omega),load_late lead _ i (by omega),m]
  by_cases q : i-514<34
  · rw [Switch.single _ _ _ q,Switch.single (!false) (Switch.load tail Switch.zero) _ q,Bool.not_not]
    by_cases h : i=521
    · subst i
      rfl
    rw [if_neg h,if_neg (by omega),if_neg (by omega)]
  rw [if_neg (by omega),load_late (Switch.bit _) _ _ (by rw [span_bit];omega),
    load_late (Switch.bit _) _ _ (by rw [span_bit];omega),span_bit,span_bit]

def rotated (a : Tape) (i : Nat) := fillTrace Switch.two (stream a i)

theorem skip (a : Tape) (j : Nat) :
    drop (rotated a 0) (1092*j)=rotated a j := by
  induction j with
  | zero => funext i; simp [drop]
  | succ j ih =>
    rw [Nat.mul_succ,Rec.split,ih,rotated,advance a j,Switch.shifted,
      ←size (a j),Switch.load_tail]
    rfl

theorem atRecord (a : Tape) (j i : Nat) (l : i<1092) :
    rotated a 0 (1092*j+i)=
      if i=521 then a j else Switch.load (record false) Switch.zero i := by
  change drop (rotated a 0) (1092*j) i=_
  rw [skip,rotated,advance a j,Switch.shifted,
    load_early _ _ Switch.zero i (by rw [size];exact l)]
  exact single _ _ l

theorem physical (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j i : Nat)
    (l : i<1092) :
    board a u p (-↑(wall u+(1092*j+i):Nat))=
      if i=521 then data a u p j else Switch.load (record false) Switch.zero i := by
  have e : drop (steps (seed a u p) 2) (wall u)=rotated (data a u p) 0 :=
    Setup.tail a u (pad u) (stream (data a u p) 0)
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(wall u+(1092*j+i):Nat):Int).toNat=wall u+(1092*j+i) by omega]
  exact (congrFun e (1092*j+i)).trans (atRecord _ _ _ l)

theorem input (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    board a u p (-↑(wall u+(1092*(base u/27+j)+521):Nat))=Positive.load a (lookup p j) := by
  rw [physical _ _ _ _ _ (by decide),if_pos rfl,data,pin,if_neg (by omega),Nat.add_sub_cancel_left]

def wallpaper (k : Nat) := Switch.load (record false) Switch.zero (k%1092)

theorem east (a : α → Bool) (u : Tally.Program α) (p : Plan α) (z : Int) (h : 0<z) :
    board a u p z=false := RingScan.blank _ _ h

theorem periodic (k : Nat) : wallpaper (1092+k)=wallpaper k := by
  rw [wallpaper,wallpaper,show (1092+k)%1092=k%1092 by omega]

theorem westSide (a : α → Bool) (u : Tally.Program α) (p : Plan α) (k : Nat) :
    board a u p (-↑(left u p+k:Nat))=wallpaper k := by
  rw [left,show wall u+1092*(base u/27+p.length)+k=
      wall u+(1092*(base u/27+p.length+k/1092)+k%1092) by omega,
    physical _ _ _ _ _ (by omega),outside _ _ _ _ (by omega),wallpaper]
  split
  · have z := single false (k%1092) (by omega)
    rw [if_pos (by assumption)] at z
    exact z.symm
  rfl

private theorem constant (b : Bool) :
    ∃q : Pin α,∀a, b=Positive.load a q := by
  cases b
  · exact ⟨.z,fun _ => rfl⟩
  exact ⟨.o,fun _ => rfl⟩

theorem wire (u : Tally.Program α) (p : Plan α) (z : Int) :
    ∃q : Pin α,∀a,board a u p z=Positive.load a q := by
  by_cases e : 0<z
  · exact ⟨.z,fun a => east a u p z e⟩
  obtain ⟨i,rfl⟩ : ∃i : Nat,z= -↑i := ⟨(-z).toNat,by omega⟩
  by_cases g : wall u≤i
  · let k := i-wall u
    have h : i=wall u+(1092*(k/1092)+k%1092) := by unfold k;omega
    rw [h]
    by_cases t : k%1092=521
    · exact ⟨pin u p (k/1092),fun a => by rw [physical _ _ _ _ _ (by omega),if_pos t];rfl⟩
    obtain ⟨q,d⟩ := constant (α:=α) (Switch.load (record false) Switch.zero (k%1092))
    exact ⟨q,fun a => by rw [physical _ _ _ _ _ (by omega),if_neg t];exact d a⟩
  obtain ⟨q,h⟩ := Setup.wire u (pad u) i (Nat.lt_of_not_ge g)
  refine ⟨q,fun a => ?_⟩
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]
  exact h a (stream (data a u p) 0)

theorem projection (u : Tally.Program α) (p : Plan α) :
    ∃q : Int → Pin α,∀a z,board a u p z=Positive.load a (q z) := by
  exact ⟨fun z => Classical.choose (wire u p z),
    fun a z => Classical.choose_spec (wire u p z) a⟩

end Field.Pair.Prime.SixPulse.Command.Nor.Initial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
