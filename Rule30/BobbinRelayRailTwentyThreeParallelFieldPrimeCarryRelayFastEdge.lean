import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastCases

/-!
The first twenty-ray plate forces two possible five-trit prefixes. The second forces three possible ten-trit prefixes. After the third the first twelve trits agree with Q.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

open Columns

theorem firstFive (a : u.length=5) : ∃b,sweep u=short b := by
  obtain ⟨i,g,rfl⟩ := five_cases a
  have e := branchAt (w:=fixed (short true)) (z:=fixed (short false)) g (by rfl) front
  rw [sweep,←runAt g,front_ok,e,constAt g,constAt g]
  cases front.testBit i
  · exact ⟨false,rfl⟩
  exact ⟨true,rfl⟩

private theorem append (h : i<243) (u : Trace) (v : Band) :
    column i (fixed u++v)=u++column i v := by
  change (fixed u++v).map (Columns.read i)=_
  rw [List.map_append,show (fixed u).map (Columns.read i)=u from constAt h u]
  rfl

theorem secondFive (b : Bool) (a : u.length=5) : ∃k,sweep (short b++u)=middle k := by
  obtain ⟨i,g,rfl⟩ := five_cases a
  have p := branchAt (w:=fixed (middle 1)) (z:=fixed (middle 2)) g (by rfl) (side b)
  have q := branchAt (w:=fixed (middle 0))
    (z:=branch (side b) (fixed (middle 1)) (fixed (middle 2))) g (by rfl) (back b)
  rw [sweep,←append g,←runAt g,back_ok,q,p,constAt g,constAt g,constAt g]
  split
  · exact ⟨0,rfl⟩
  split
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem lastTwo (k : Fin 3) (a : u.length=2) : sweep (middle k++u)=history := by
  obtain ⟨i,g,rfl⟩ := two_cases a
  rw [sweep,←append g,←runAt g,final_ok,constAt g]

theorem early (u v : Trace) : ∃w,sweep (u++v)=sweep u++w ∧ w.length=v.length := by
  rw [sweep,Shield.longer,sweep]
  exact ⟨_,rfl,Shift.span ..⟩

theorem ten (a : u.length=10) : ∃k,sweep (sweep u)=middle k := by
  obtain ⟨b,t⟩ := firstFive (u:=u.take 5) (by rw [List.length_take,a];decide)
  obtain ⟨v,e,l⟩ := early (u.take 5) (u.drop 5)
  rw [List.take_append_drop,t] at e
  rw [List.length_drop,a] at l
  rw [e]
  exact secondFive b l

/-- No legality or periodicity assumption on these twelve trits. -/
theorem twelve (a : u.length=12) : sweep (sweep (sweep u))=history := by
  obtain ⟨k,t⟩ := ten (u:=u.take 10) (by rw [List.length_take,a];decide)
  obtain ⟨v,e,l⟩ := early (u.take 10) (u.drop 10)
  obtain ⟨w,f,q⟩ := early (sweep (u.take 10)) v
  rw [List.take_append_drop] at e
  rw [l,List.length_drop,a] at q
  rw [e,f,t]
  exact lastTwo k q

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
