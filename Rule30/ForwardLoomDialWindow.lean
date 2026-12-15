import Rule30.ForwardLoomDialSpan

/-! Every command from the end of the writing frame through
the selected read has two complete parses in two distinct orbits.
One generated symbol differs. All other symbols coincide. -/
namespace Rule30.SparseTag.Ratio.Dial
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, limit → scope
open Rotor.Front.Pair.Compass.Queue.Flare

variable (n : Nat) {m k : Nat}

private theorem difference (i : Nat) (u v : Bits) :
    launch (3*i) (u++true::v)=launch (3*i) (u++false::v)+2^(defects (i+u.length)) := by
  rw [added,added,defects,show 3*(i+u.length)+1=scope (3*i) u+1 by unfold scope;omega,
    Nat.add_right_comm _ (launch (3*i) u),Nat.pow_succ,←Nat.mul_add]
  have h : digit (true::v)=digit (false::v)+2 := by simp [digit,Bool.toNat];omega
  rw [h]

def origin (n m : Nat) (b : Bool) := if b then start n (entry n) else variant n (writer n m)

theorem interval (l : m≤n) (a : k≤(waiting n m).length) (b : Bool)
    (j : Nat) (w : Bits) (r : precision j w≤address n+1) :
    let i := begin m+k
    (ref n).parse (sampleAt n (origin n m b) (ageAt n i)) j w=true ↔
      j=3*i ∧ w=tape n m k b := by
  let i := begin m+k
  have g := (width n l).1
  have u := (inside n l).2
  have h : i≤index n := by unfold i;omega
  have e := date n h
  unfold i at e
  rw [current n l a] at e
  change entry n+ageAt n i=launch (3*i) (tape n m k true) at e
  cases b
  · have t := difference i (prefixAt n m k) (after n m k)
    rw [show i+(prefixAt n m k).length=writer n m by
        unfold i prefixAt;rw [List.length_drop];omega] at t
    have d : entry n+lag n (defects (writer n m))+ageAt n i=
        launch (3*i) (tape n m k false)+2^(address n+4) := by
      have s := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
        (by unfold defects address;omega : defects (writer n m)≤address n+4)
      unfold lag
      unfold tape at e ⊢
      omega
    obtain ⟨x,v⟩ := Nat.pow_dvd_pow 2 (by omega : precision j w≤address n+4)
    have f := leading n (launch (3*i) (tape n m k false)) 0 rfl j w r
    rw [reads n _ _ j w r,Nat.add_zero] at f
    dsimp only
    rw [origin,if_neg Bool.false_ne_true,variant]
    rw [reads n _ _ j w r,d,v,Nat.add_mul_mod_self_left]
    exact f
  dsimp only
  rw [origin,if_pos rfl]
  exact leading n _ _ e j w r

theorem complete (l : m≤n) (a : k≤(waiting n m).length) (b : Bool) :
    let i := begin m+k
    (ref n).parse (sampleAt n (origin n m b) (ageAt n i)) (3*i) (tape n m k b)=true := by
  have d := fits n l a b
  exact (interval n l a b _ _ (by unfold precision address;omega)).mpr ⟨rfl,rfl⟩

end Rule30.SparseTag.Ratio.Dial
