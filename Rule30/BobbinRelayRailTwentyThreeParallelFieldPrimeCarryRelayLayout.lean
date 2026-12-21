import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayInput

/-!
One physical input site per command record. All locations in the initial
row are constants or positive literal copies. The fixed 744-cell periodic
supply begins after the last input, irrespective of the assignment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Start
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Positive (Plan Pin)
open Switch (load_early load_late load_append span_bit)

variable {α : Type}

private def lead := latch++[2]
private def tail : List Tile := [0,1,2,1,2]++(rear++word)

theorem single (d : Bool) (i : Nat) (l : i<744) :
    Switch.load (field d) Switch.zero i=
      if i=281 then d else Switch.load (field false) Switch.zero i := by
  have shape (b : Bool) : field b=lead++(Switch.bit (!b)++tail) := by cases b <;> rfl
  have m : span lead=274 := by rfl
  simp only [shape,load_append]
  by_cases e : i<274
  · rw [if_neg (by omega)]
    exact load_early _ _ _ _ (by omega)
  rw [load_late lead _ i (by omega),load_late lead _ i (by omega),m]
  by_cases q : i-274<34
  · rw [Switch.single _ _ _ q,Switch.single (!false) (Switch.load tail Switch.zero) _ q,Bool.not_not]
    by_cases h : i=281
    · subst i
      rfl
    rw [if_neg h,if_neg (by omega),if_neg (by omega)]
  rw [if_neg (by omega),load_late (Switch.bit _) _ _ (by rw [span_bit];omega),
    load_late (Switch.bit _) _ _ (by rw [span_bit];omega),span_bit,span_bit]

def rotated (a : Tape) (i : Nat) := fillTrace Switch.two (stream a i)

theorem skip (a : Tape) (j : Nat) :
    drop (rotated a 0) (744*j)=rotated a j := by
  induction j with
  | zero => funext i; simp [drop]
  | succ j ih =>
    rw [Nat.mul_succ,Rec.split,ih,rotated,advance a j,Switch.shifted,
      ←span_field (a j),Switch.load_tail]
    rfl

theorem atRecord (a : Tape) (j i : Nat) (l : i<744) :
    rotated a 0 (744*j+i)=
      if i=281 then a j else Switch.load (field false) Switch.zero i := by
  change drop (rotated a 0) (744*j) i=_
  rw [skip,rotated,advance a j,Switch.shifted,
    load_early _ _ Switch.zero i (by rw [span_field];exact l)]
  exact single _ _ l

theorem physical (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j i : Nat)
    (l : i<744) :
    board a u p (-↑(wall u+(744*j+i):Nat))=
      if i=281 then data a u p j else Switch.load (field false) Switch.zero i := by
  have e : drop (steps (seed a u p) 2) (wall u)=rotated (data a u p) 0 :=
    Setup.tail a u (pad u) (stream (data a u p) 0)
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(wall u+(744*j+i):Nat):Int).toNat=wall u+(744*j+i) by omega]
  exact (congrFun e (744*j+i)).trans (atRecord _ _ _ l)

theorem input (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    board a u p (-↑(wall u+(744*(base u/18+j)+281):Nat))=Positive.load a (lookup p j) := by
  rw [physical _ _ _ _ _ (by decide),if_pos rfl,data,pin,if_neg (by omega),Nat.add_sub_cancel_left]

def wallpaper (k : Nat) := Switch.load (field false) Switch.zero (k%744)

theorem east (a : α → Bool) (u : Tally.Program α) (p : Plan α) (z : Int) (h : 0<z) :
    board a u p z=false := RingScan.blank _ _ h

theorem periodic (k : Nat) : wallpaper (744+k)=wallpaper k := by
  rw [wallpaper,wallpaper,show (744+k)%744=k%744 by omega]

theorem westSide (a : α → Bool) (u : Tally.Program α) (p : Plan α) (k : Nat) :
    board a u p (-↑(left u p+k:Nat))=wallpaper k := by
  rw [left,show wall u+744*(base u/18+p.length)+k=
      wall u+(744*(base u/18+p.length+k/744)+k%744) by omega,
    physical _ _ _ _ _ (by omega),outside _ _ _ _ (by omega),wallpaper]
  split
  · have z := single false (k%744) (by omega)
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
    have h : i=wall u+(744*(k/744)+k%744) := by unfold k;omega
    rw [h]
    by_cases t : k%744=281
    · exact ⟨pin u p (k/744),fun a => by rw [physical _ _ _ _ _ (by omega),if_pos t];rfl⟩
    obtain ⟨q,d⟩ := constant (α:=α) (Switch.load (field false) Switch.zero (k%744))
    exact ⟨q,fun a => by rw [physical _ _ _ _ _ (by omega),if_neg t];exact d a⟩
  obtain ⟨q,h⟩ := Setup.wire u (pad u) i (Nat.lt_of_not_ge g)
  refine ⟨q,fun a => ?_⟩
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]
  exact h a (stream (data a u p) 0)

theorem projection (u : Tally.Program α) (p : Plan α) :
    ∃q : Int → Pin α,∀a z,board a u p z=Positive.load a (q z) := by
  exact ⟨fun z => Classical.choose (wire u p z),
    fun a z => Classical.choose_spec (wire u p z) a⟩

end Field.Pair.Prime.SixPulse.Command.Start

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
