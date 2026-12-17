import Rule30.GridProductOperation

/-!
Each handoff consumes exactly three previously unseen literal
positions. Keeping the physical side bit as well as the operation
makes the first n instructions equivalent to the first 3n inputs.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)

def Same (w v : Digits) (n : Nat) := ∀ i<n,w i=v i

theorem initial_prefix (m : Nat) (p : Data) {w v : Digits} {k : Nat} (g : Same w v k) :
    ∀ i> -(↑(beginTime m+k):Int),install m p w i=install m p v i := by
  intro i l
  unfold beginTime at l
  unfold install Wire.Beat.load Wire.Peres.put
  dsimp only
  split
  · split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rw [g _ (by omega)]
  rfl

theorem above (m : Nat) (p : Data) {w v : Digits} {j k : Nat}
    (g : Same w v (3*j+k)) :
    ∀ i> -(↑k:Int),rowAt m p w j i=rowAt m p v j i := by
  intro i l
  unfold rowAt view
  exact light_cone (fun s r _ => initial_prefix m p g _ (by omega))

theorem captured (m : Nat) (p : Data) {w v : Digits} {j k : Nat}
    (g : Same w v (3*j+k)) (e : rowAt m p w j (-↑k)=rowAt m p v j (-↑k)) :
    Same w v (3*j+k+1) := by
  intro i l
  by_cases r : i=3*j+k
  · rw [r]
    by_cases f : w (3*j+k)=v (3*j+k)
    · exact f
    have d : Wire.Head.differs w v (3*j+k) := ⟨f,g⟩
    exact False.elim ((enters m p (t:=3*j) (k:=k) d).1 e)
  exact g i (by omega)

theorem local_unique (m : Nat) (p : Data) {w v : Digits} {j : Nat}
    (g : Same w v (3*j)) :
    instruction m p w j=instruction m p v j ↔ Same w v (3*(j+1)) := by
  have e : ∀ i≥1,rowAt m p w j i=rowAt m p v j i :=
    fun i l => above m p (j:=j) (k:=0) g _ (by omega)
  rw [instruction,instruction,equivalent e,Nat.mul_succ]
  constructor
  · rintro ⟨a,b,c⟩
    have v0 := captured m p (j:=j) (k:=0) g a
    have v1 := captured m p (j:=j) (k:=1) v0 b
    exact captured m p (j:=j) (k:=2) v1 c
  intro h
  have f := above m p (j:=j) (k:=3) h
  exact ⟨f _ (by decide),f _ (by decide),f _ (by decide)⟩

theorem injection (m : Nat) (p : Data) (w v : Digits) (n : Nat) :
    (∀ j<n,instruction m p w j=instruction m p v j) ↔ Same w v (3*n) := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i l => by omega
    exact fun _ j l => by omega
  | succ n ih =>
    constructor
    · intro g
      have d := ih.mp (fun j l => g j (by omega))
      exact (local_unique m p d).mp (g n (by omega))
    intro h j l
    have g : Same w v (3*j) := fun i u => h _ (by omega)
    exact (local_unique m p g).mpr (fun i u => h _ (by omega))

end Rule30.Grid.Product
