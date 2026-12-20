import Rule30.BobbinRelayRailTwentyThreeBreak

/-!
A finite piece of the array's eastern background gives arbitrarily
many faithful clock cycles, followed by an unavoidable first missed
high on the moving cut. Both time bounds concern one unedited orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth
open Fifteen.Branch.Pick.Short
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler
variable {x : Row} {p j : Int} {k : Nat}

def clip (k : Nat) (a : Data) : Row :=
  fun j => if j<46*↑k+3 then board 0 a j else false

theorem safe (k : Nat) (a : Data) (t : Nat) (h : t≤23*k) (j : Int) (l : j≤2) :
    frame (clip k a) t j=frame (board 0 a) t j := by
  apply light_cone
  intro u _ e
  rw [clip,if_pos (by omega)]

theorem clipped (k : Nat) (a : Data) : ∀j : Int,j≥46*↑k+3 → clip k a j=false := by
  intro j h;rw [clip,if_neg (by omega)]

theorem retains (k : Nat) (a : Data) (i n : Nat) (h : n≤k) :
    frame (clip k a) (23*n) (-372*↑i-5)=phase (a i) n := by
  rw [safe _ _ _ (by omega) _ (by omega),frame,
    show -372*↑i-5+↑(23*n:Nat)=0+↑(23*n:Nat)-372*↑i-5 by omega]
  exact read (load _ _) i n

theorem high (k : Nat) (a : Data) (n : Nat) (h : n≤k) :
    frame (clip k a) (23*n) 0=true := by
  rw [safe _ _ _ (by omega) _ (by omega),frame,orbit,board,if_pos (by omega),
    Int.sub_self]
  decide +kernel

theorem low (k : Nat) (a : Data) : frame (clip k a) 1 0=false := by
  have h (i : Int) (l : 0≤i) (u : i<3) :
      clip k a i=base.testBit (298-i.toNat) := by
    rw [clip,if_pos (by omega),board,if_pos l,Int.sub_zero,Nat.mod_eq_of_lt (by omega)]
  change localRule (clip k a 0) (clip k a 1) (clip k a 2)=false
  rw [h 0 (by decide) (by decide),h 1 (by decide) (by decide),h 2 (by decide) (by decide)]
  decide +kernel

theorem missed (k : Nat) (a : Data) :
    ∃n,k<n ∧ n≤jump (23*k+2) ∧ frame (clip k a) (23*n) 0=false ∧
      ∀m<n,frame (clip k a) (23*m) 0=true := by
  have e : frame (clip k a) (0+1) 0≠frame (clip k a) 0 0 := by
    rw [show frame (clip k a) 0 0=true from high k a 0 (by omega),low];decide
  have g := difference (k:=23*k+2) (clipped k a) (by omega) 0 1 e
  simp only [Nat.one_mul,Nat.zero_add,show frame (clip k a) 0 0=true from high k a 0 (by omega)] at g
  obtain ⟨n,l,z,r⟩ := g
  exact ⟨n,Nat.lt_of_not_le (fun h => z (high k a n h)),l,Bool.eq_false_iff.mpr z,r⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit
