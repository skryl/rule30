import Rule30.ForwardLoomDialWait

/-! Locate a genuine discrepancy before the coherent comparison
interval. Both full initial word parses pass, but the next empty
Queue record fails before the chosen write. This precludes reading
the diagnostic as a second legal computation of the initial word. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Depth (group)

variable (n : Nat) {m i j : Nat}

theorem shared (l : i≤index n) (h : j+(atStep n j).tape.length<i) :
    (ref n).parse (sampleAt n (variant n i) (ageAt n j)) (3*j) (atStep n j).tape=true := by
  have d : precision (3*j) (atStep n j).tape≤defects i := by unfold precision defects;omega
  have b : defects i≤address n+1 := by unfold defects address;omega
  have a := date n (by omega : j≤index n)
  change entry n+ageAt n j=launch (3*j) (atStep n j).tape at a
  obtain ⟨g,y,_⟩ := resolve n b
  obtain ⟨r,z⟩ := Nat.pow_dvd_pow 2 d
  rw [variant,reads _ _ _ _ _ (by omega),Nat.add_right_comm,a,y,z,Nat.mul_assoc,
    Nat.add_mul_mod_self_left]

theorem empty (l : i<index n) (h : j+(atStep n j).tape.length=i) :
    (ref n).parse (sampleAt n (variant n i) (ageAt n j)) (3*j) (atStep n j).tape=false := by
  have d : precision (3*j) (atStep n j).tape=defects i+2 := by unfold precision defects;omega
  have b : defects i+2≤address n+1 := by unfold defects address;omega
  have a := date n (by omega : j≤index n)
  change entry n+ageAt n j=launch (3*j) (atStep n j).tape at a
  obtain ⟨g,y,w⟩ := resolve n (by omega : defects i≤address n+1)
  apply Bool.eq_false_iff.mpr
  intro f
  rw [variant,reads _ _ _ _ _ (by omega),Nat.add_right_comm,a,d] at f
  have z := ForwardLoom.History.cancel (Nat.two_pow_pos (defects i+2))
    (show (launch (3*j) (atStep n j).tape+lag n (defects i))%2^(defects i+2)=
      (launch (3*j) (atStep n j).tape+0)%2^(defects i+2) from f)
  rw [y,Nat.zero_mod,Nat.pow_add,Nat.mul_mod_mul_left] at z
  have r := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (defects i))
    (show 2^(defects i)*(g%2^2)=2^(defects i)*0 by rw [z,Nat.mul_zero])
  omega

def rawFrame (m : Nat) := 14*(2*m+1)

theorem sentinel (l : m≤n) :
    let j := rawFrame m
    j+(atStep n j).tape.length=writer n m := by
  let v := group (3*(n+1)-(2*m+1))++[Duel.tag false]++Depth.arm (n+1) true
  have a : raw n true=inputs (group (2*m+1))++inputs v := by
    change inputs (Depth.line (3*(n+1)) (n+1) false)=_
    have g : group (3*(n+1))=group (2*m+1)++group (3*(n+1)-(2*m+1)) := by
      rw [←Depth.add,show 2*m+1+(3*(n+1)-(2*m+1))=3*(n+1) by omega]
    rw [Depth.line,Depth.arm,g]
    simp only [v,inputs,List.flatMap_append,List.append_assoc]
  have y := congrArg List.length a
  rw [Ratio.length,List.length_append,Lift.widthIn,Depth.count] at y
  have b := (load (group (2*m+1))).arrival (inputs v)
  rw [Lift.widthIn,Depth.count] at b
  have h : atStep n (rawFrame m)=atPhase 0 (inputs v++stream (group (2*m+1))) := by
    rw [atStep,Focus.Path.state,a]
    exact b
  dsimp only
  rw [h]
  change rawFrame m+(inputs v++stream (group (2*m+1))).length=_
  rw [List.length_append,lineSize,Depth.count,writer,rawFrame]
  omega

theorem disrupted (l : m≤n) :
    let i := writer n m
    let j := rawFrame m
    j<begin m ∧
    (ref n).parse (sampleAt n (start n (entry n)) (ageAt n j)) (3*j) (atStep n j).tape=true ∧
    (ref n).parse (sampleAt n (variant n i) (ageAt n j)) (3*j) (atStep n j).tape=false := by
  have q := (inside n l).2
  have h := sentinel n l
  dsimp only at h
  have a := date n (by omega : rawFrame m≤index n)
  refine ⟨by unfold begin rawFrame;omega,?_,empty n (by omega) h⟩
  exact (leading n _ _ a _ _ (by unfold precision address;omega)).mpr ⟨rfl,rfl⟩

end Rule30.SparseTag.Ratio.Dial
