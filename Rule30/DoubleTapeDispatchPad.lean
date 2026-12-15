import Rule30.DoubleTapeDispatchRelease

/-! A finite run of zero digits realizes the same packet as an
infinite zero tail. The lower half beyond the packet is then
available for arbitrary further operations. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq Pins)
open Rule30.Plan.Packed (pack pack_bit)
open Two.Feedback.Five
set_option Elab.async false

def material (n : Nat) := pack (fun i => Direction.Cascade.profile 0 (-16*n+i)) (2*(8*n))
def pad (n : Nat) := load (material n) (8*n) (2*(8*n))
def later (x : Row) (n : Nat) := Guarded.after x (8*n) (2*(8*n))

variable {x y : Row} {n k v : Nat}

theorem pad.pins (n : Nat) (e : Pins x k y) : Pins (pad n x) (16*n+k) (pad n y) := by
  rw [show 16*n=2*(8*n) by omega]
  exact load.pins _ _ _ (Nat.le_refl _) e

theorem pad.shadow (a : LeftEq x (pad n y)) (g : x 1=true) :
    LeftEq (later x n) y ∧ ∃ z : Row, Tail z 0 ∧ (∀ i≥0,z i=x i) ∧
      ∀ i≥0, later x n i=frame z (8*n) (edge 0 n+i) := by
  obtain ⟨f,r⟩ := load.full a
  let z : Row := fun i => if i<0 then Direction.Cascade.profile 0 i else x i
  have t : Tail z 0 := Direction.Cascade.profile.train (fun _ hi => if_pos hi) g
  have high : ∀ i≥0,z i=x i := fun _ hi => if_neg (by omega)
  refine ⟨r,z,t,high,?_⟩
  have same (i : Int) (lo : -16*(n:Int)≤i) : x i=z i := by
    by_cases low : i<0
    · have u := f (i+16*n).toNat (by omega)
      rw [material,pack_bit,decide_eq_true (by omega),Bool.true_and,
        show -↑(2*(8*n):Nat)+↑(i+16*n).toNat=i by omega,
        show -16*(n:Int)+↑(i+16*n).toNat=i by omega] at u
      exact u.trans (if_pos low).symm
    exact (high i (by omega)).symm
  intro i hi
  rw [later,Guarded.after,shift,show i+ -↑(2*(8*n):Nat)=edge 0 n+i by unfold edge;omega]
  exact Ruler.same same _ _ (by unfold edge;omega)

theorem pad.run (a : LeftEq x (pad n y)) (g : x 1=true) (f : Fits x 0 305 v) :
    LeftEq (later x n) y ∧ Fits (later x n) 0 305 (steps v n) := by
  obtain ⟨r,z,t,high,same⟩ := shadow a g
  have start : Fits z 0 305 v := fun i hi => (high _ (by omega)).trans (f i hi)
  refine ⟨r,?_⟩
  intro i hi
  rw [Int.zero_add,same _ (by omega)]
  exact walk t start n i hi

theorem pad.ready (a : LeftEq x (pad n y)) (g : x 1=true) (lo : 608≤n) :
    LeftEq (later x n) y ∧ ∃ p, Fits (later x n) 0 305 (packet (x 0) p) := by
  obtain ⟨r,z,t,high,same⟩ := shadow a g
  obtain ⟨p,f⟩ := Dispatch.ready t n lo
  refine ⟨r,p,?_⟩
  intro i hi
  rw [Int.zero_add,same _ (by omega),←high 0 (by decide)]
  exact f.2 i hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
