import Rule30.CompassBellApertureSevenSoundPowerWork

/-! On every negative input the candidate tick is strictly
inside the wait of a real productive command. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming body → digit, launch → ignite
open SparseTag (Bits)

theorem readCost (j n : Nat) :
    4*ignite (3*j) (group (n+1))<3*2^(3*(j+4*(n+1))) := by
  have h := (Rotor.Front.Pair.Compass.Queue.range (3*j) (group n)).2
  have e : 3*(j+4*(n+1))=limit (3*j) (group n)+12 := by
    rw [limit,width];omega
  rw [join,added,show digit (group 1)=2342 from rfl,e,Nat.pow_add,
    show 2^12=4096 from rfl]
  have := Nat.two_pow_pos (limit (3*j) (group n));omega

theorem writeCost (j n : Nat) :
    2*2^(3*(j+4*(n+1)))<ignite (3*(j+1)) ((group (n+1)).tail++A) := by
  have e : limit (3*(j+1)) (group (n+1)).tail=3*(j+4*(n+1)) := by
    rw [limit,List.length_tail,width];omega
  rw [added,show digit A=2342 from rfl,e]
  have := Nat.two_pow_pos (3*(j+4*(n+1)));omega

theorem near (w : Bits) :
    let H := 2^(3*trial w)
    3*H≤4*(entry w+age w) ∧ entry w+age w≤2*H := by
  have a := room w.length (bracket w) _ (brackets w).2
  have b := room w.length (bracket w) _ (Nat.le_refl _)
  rw [arrival]
  change 3*target _ _≤4*date _ _ _ ∧ date _ _ _≤2*target _ _
  unfold date delay;omega

theorem stamp (w : Bits) (h : ¬Power (number w)) (j : Nat) :
    entry w+Flare.Focus.Path.elapsed program (raw w) j=ignite (3*j) (source w j).tape :=
  (Flare.Focus.Path.reaches (laterLive w h j)).2

theorem crossing (w : Bits) (h : ¬Power (number w)) :
    ∃j p n,p%4=1 ∧ j+4*(n+1)=trial w ∧
      source w j=cfg p (group (n+1)) ∧
      source w (j+1)=cfg (p+1) ((group (n+1)).tail++A) ∧
      start w j<time w ∧ time w<start w (j+1) := by
  obtain ⟨j,p,n,u,l,z⟩ := worker w h
  have y : source w (j+1)=cfg (p+1) ((group (n+1)).tail++A) :=
    (Flare.Focus.Path.successor ..).trans ((congrArg CTS.next z).trans (again p n u))
  refine ⟨j,p,n,u,l,z,y,?_,?_⟩
  · have b := readCost j n
    rw [l] at b
    have a := stamp w h j
    rw [z] at a
    change _=ignite _ (group (n+1)) at a
    have g := (near w).1
    exact Nat.mul_lt_mul_of_pos_left (by omega) (positive _)
  have b := writeCost j n
  rw [l] at b
  have a := stamp w h (j+1)
  rw [y] at a
  change _=ignite _ ((group (n+1)).tail++A) at a
  have g := (near w).2
  exact Nat.mul_lt_mul_of_pos_left (by omega) (positive _)

theorem recurrent (w : Bits) (h : ¬Power (number w)) (i : Nat) :
    ∃j≥i,∃p n,p%4=1 ∧ source w j=cfg p (group (n+1)) ∧
      source w (j+1)=cfg (p+1) ((group (n+1)).tail++A) := by
  have cycle : ∃j≥i,∃p n,p%4=1 ∧ source w j=cfg p (group (n+1)) := by
    induction i with
    | zero =>
      obtain ⟨j,p,n,l,_,a⟩ := worker w h
      exact ⟨_,Nat.zero_le _,p,n,l,a⟩
    | succ i ih =>
      obtain ⟨j,b,p,n,l,a⟩ := ih
      have r : source w (j+4)=step (source w j) 4 := Flare.Focus.Path.plus ..
      rw [a,repeatBlock _ _ l] at r
      exact ⟨_,by omega,p+4,n,by omega,r⟩
  obtain ⟨j,b,p,n,l,a⟩ := cycle
  exact ⟨j,b,p,n,l,a,(Flare.Focus.Path.successor ..).trans
    ((congrArg CTS.next a).trans (again p n l))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
