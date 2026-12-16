import Rule30.DrumPitchLogicIntakePair

/-! During the quiet interval the independent bits have already met.
One column over 16 consecutive ticks and one simultaneous strip of
16 consecutive sites each realize every two-input Boolean function. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair.Gates
open Packet
open Recurrent (frame frame_add translate)
open DrumMirror.Rail (shifted)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def image (a c : Bool) := Window.runPrefix (route.take 66) (wake a c)

theorem room (p : Source) (a c : Bool) (tail : Row) :
    Has (frame (p.base a c tail) 264) 0 692 (image a c) := by
  have q := p.afterCard a c tail 0
  have h := protectedRoute
  rw [←List.take_append_drop 66 route,List.append_assoc] at q
  rw [←List.take_append_drop 66 route,List.all_append,Bool.and_eq_true] at h
  have l : (route.take 66).length=66 := by rw [List.length_take,lengths.2];rfl
  have z := (Window.march q h.1 (by rw [l];decide)).data
  rw [l,stepBy,←frame_add] at z
  exact z

theorem site (p : Source) (a c : Bool) (tail : Row) (t i : Nat)
    (l : t≤i) (r : i+t<692) :
    run (p.row a c tail) (3432+t) ((i:Int)-1591) =
      (evolve (image a c) t).testBit (i-t) := by
  have z := (room p a c tail).after (m:=i-t+1) t (by omega) (i-t) (by omega)
  unfold frame at z
  rw [translate,←run_add] at z
  rw [Source.row,shifted]
  exact (East.sameSite (by omega) (by omega)).trans z.symm

/-- Table index is read least significant bit first on 00, 01, 10, 11. -/
def offsets (w x y z : Bool) : Nat × Nat :=
  [(8,15),(5,0),(4,4),(12,6),(14,9),(11,12),(9,3),(2,7),
   (13,8),(6,13),(3,14),(1,5),(0,10),(10,2),(15,11),(7,1)][
     w.toNat+2*x.toNat+4*y.toNat+8*z.toNat]!

theorem bounds : ∀w x y z,(offsets w x y z).1<16 ∧ (offsets w x y z).2<16 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem readings : ∀a c w x y z : Bool,
    let q := offsets w x y z
    let v := if a then (if c then z else y) else (if c then x else w)
    (evolve (image a c) (84+q.1)).testBit (397-(84+q.1))=v ∧
    (evolve (image a c) 33).testBit (463+q.2-33)=v := by decide +kernel

/-- Pick the column time and strip position by the desired Boolean
function alone, before choosing a program, an input, or a tail. -/
theorem allTables (f : Bool → Bool → Bool) :
    ∃t i : Nat,t<16 ∧ i<16 ∧ ∀(p : Source) a c tail,
      run (p.row a c tail) (3516+t) (-1194)=f a c ∧
      run (p.row a c tail) 3465 (-1128+(i:Int))=f a c := by
  let w := f false false
  let x := f false true
  let y := f true false
  let z := f true true
  obtain ⟨h,k⟩ := bounds w x y z
  refine ⟨_,_,h,k,?_⟩
  intro p a c tail
  have u := site p a c tail (84+(offsets w x y z).1) 397 (by omega) (by omega)
  have v := site p a c tail 33 (463+(offsets w x y z).2) (by omega) (by omega)
  have e : (if a then (if c then z else y) else (if c then x else w))=f a c := by
    cases a <;> cases c <;> rfl
  obtain ⟨d,g⟩ := readings a c w x y z
  constructor
  · exact (East.sameSite (by omega) (by omega)).trans (u.trans (d.trans e))
  exact (East.sameSite (by omega) (by omega)).trans (v.trans (g.trans e))

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair.Gates
