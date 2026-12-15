import Rule30.CompassBellApertureSevenSoundCensusWork

/-! On every negative input the candidate tick is strictly
inside the wait of a real productive command. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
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

theorem smallEntry (v : Bits) (b : Bool) :
    4*entry v b≤target v.length := by
  have h := (Rotor.Front.Pair.Compass.Queue.range 0 (raw v b)).2
  rw [limit,full,Nat.zero_add] at h
  have g : 3*length v.length+2≤3*index v.length := by unfold index;omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) g
  rw [Nat.pow_add 2 _ 2,show 2^2=4 from rfl] at e
  unfold entry target;omega

theorem near (v : Bits) (b : Bool) :
    let H := 2^(3*index v.length)
    3*H≤4*(entry v b+wait v) ∧ entry v b+wait v≤2*H := by
  have g := smallEntry v b
  have e := smallEntry v (parity v)
  have a := appointed v
  unfold target at *
  dsimp only
  omega

theorem stamp (v : Bits) (b : Bool) (h : ¬Power (number v b)) (j : Nat) :
    entry v b+Flare.Focus.Path.elapsed program (raw v b) j=ignite (3*j) (source v b j).tape :=
  (Flare.Focus.Path.reaches (laterLive v b h j)).2

theorem crossing (v : Bits) (b : Bool) (h : ¬Power (number v b)) :
    ∃j p n,p%4=1 ∧ j+4*(n+1)=index v.length ∧
      source v b j=cfg p (group (n+1)) ∧
      source v b (j+1)=cfg (p+1) ((group (n+1)).tail++A) ∧
      start v b j<time v ∧ time v<start v b (j+1) := by
  obtain ⟨j,p,n,u,l,z⟩ := worker v b h
  have y : source v b (j+1)=cfg (p+1) ((group (n+1)).tail++A) :=
    (Flare.Focus.Path.successor ..).trans ((congrArg CTS.next z).trans (again p n u))
  refine ⟨j,p,n,u,l,z,y,?_,?_⟩
  · have c := readCost j n
    rw [l] at c
    have a := stamp v b h j
    rw [z] at a
    change _=ignite _ (group (n+1)) at a
    have g := (near v b).1
    exact Nat.mul_lt_mul_of_pos_left (by omega) (positive _)
  have c := writeCost j n
  rw [l] at c
  have a := stamp v b h (j+1)
  rw [y] at a
  change _=ignite _ ((group (n+1)).tail++A) at a
  have g := (near v b).2
  exact Nat.mul_lt_mul_of_pos_left (by omega) (positive _)

theorem recurrent (v : Bits) (b : Bool) (h : ¬Power (number v b)) (i : Nat) :
    ∃j≥i,∃p n,p%4=1 ∧ source v b j=cfg p (group (n+1)) ∧
      source v b (j+1)=cfg (p+1) ((group (n+1)).tail++A) := by
  have cycle : ∃j≥i,∃p n,p%4=1 ∧ source v b j=cfg p (group (n+1)) := by
    induction i with
    | zero =>
      obtain ⟨j,p,n,l,_,a⟩ := worker v b h
      exact ⟨_,Nat.zero_le _,p,n,l,a⟩
    | succ i ih =>
      obtain ⟨j,c,p,n,l,a⟩ := ih
      have r : source v b (j+4)=step (source v b j) 4 := Flare.Focus.Path.plus ..
      rw [a,repeatBlock _ _ l] at r
      exact ⟨_,by omega,p+4,n,by omega,r⟩
  obtain ⟨j,c,p,n,l,a⟩ := cycle
  exact ⟨j,c,p,n,l,a,(Flare.Focus.Path.successor ..).trans
    ((congrArg CTS.next a).trans (again p n l))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Census
