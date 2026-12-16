import Rule30.MovingReelSieveTrack

/-!
An unbounded family doubles the number of selected highs in
one passage. Each generated five-high run contributes two.
-/
namespace Rule30.MovingReel.Sieve
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth (replace)
open Sand (Difference)

def source : Nat → Word
  | 0 => [false,false,false,false,false,true,false]
  | n+1 => false::false::false::false::false::true::false::false::source n

def pending : Nat → Word
  | 0 => [true,true,false]
  | n+1 => true::true::false::pending n

theorem growth (n : Nat) :
    (source n).length=8*n+7 ∧ (source n).count true=n+1 ∧
    selected (source n)=pending n ∧ (pending n).count true=2*(n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have q : odd (source (n+1))=false::false::true::false::odd (source n) := by
      rw [source];unfold odd;cases source n <;> rfl
    have a : half (source (n+1))=false::true::true::true::false::false::half (source n) := by
      unfold half result
      rw [q];rfl
    have p : selected (source (n+1))=true::true::false::selected (source n) := by
      unfold selected odd
      rw [a];cases half (source n) <;> rfl
    refine ⟨?_,?_,?_,?_⟩
    · rw [source];simp only [List.length_cons,ih.1];omega
    · rw [source];simp [List.count_cons,ih.2.1]
    · rw [p,ih.2.2.1,pending]
    rw [pending];simp [List.count_cons,ih.2.2.2];omega

def flip (z : Row) (j : Int) := replace z j (!(z j))

theorem reaches (z : Row) (j : Int) (k : Nat) :
    run (flip z j) k (j+↑k)= (!(run z k (j+↑k))) := by
  have f : Difference (flip z j) z j := by
    constructor
    · rw [flip,replace,if_pos rfl]
      cases z j <;> decide
    intro i w
    rw [flip,replace,if_neg (by omega)]
  exact (by decide : ∀a b : Bool,a≠b → a= (!b)) _ _ (f.move k).1

theorem coupled (v : Word) (i : Nat) :
    let z := startAt v
    let x := run z (11*i+5)
    let y := run z (11*i+7)
    run (flip x (-17)) 2 (-15)= (!(two z i)) ∧
    run (flip x (-17)) 4 (-13)= (!(three z i)) ∧
    run (flip y (-15)) 2 (-13)= (!(three z i)) := by
  dsimp only
  have a := reaches (run (startAt v) (11*i+5)) (-17) 2
  have b := reaches (run (startAt v) (11*i+5)) (-17) 4
  have c := reaches (run (startAt v) (11*i+7)) (-15) 2
  rw [←run_add] at a b c
  exact ⟨a,b,c⟩

theorem double {v : Word} {i : Nat} {b : Bool} (a : (selected v)[i]?=some b) :
    let z := startAt v
    let t := 11*(4*i+2)+5
    run z t (-17)=b ∧ run z (t+2) (-15)=b ∧ run z (t+4) (-13)=b ∧
      run (flip (run z t) (-17)) 4 (-13)= (!b) ∧
      run (flip (run z (t+2)) (-15)) 2 (-13)= (!b) := by
  have p := filtered a
  have q := (coupled v (4*i+2)).2
  dsimp only at p
  rw [p.2.2] at q
  exact ⟨p.1,p.2.1,p.2.2,q⟩

end Rule30.MovingReel.Sieve
