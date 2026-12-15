import Rule30.Quad.GliderThresholdLayout

/-! At one fixed patch length there are many different first
arrival times. Prediction from the raw initial bits needs at least
2n+1 states on inputs representing 2n instructions. -/
namespace Rule30.Quad.Glider.Threshold
open Branch (Block)
open Lamp.Block (total plus many)
open List (replicate)

def field (n i : Nat) : Block :=
  if i≤n then replicate (n-i) .dec ++ replicate i pause
  else replicate (i-n) .inc ++ replicate (2*n-i) pause

theorem fieldValue (n i : Nat) (h : i≤2*n) :
    (field n i).length=n ∧ total (field n i)=↑i-↑n := by
  rw [field]
  split <;> rw [plus,many,many] <;>
    simp only [List.length_append,List.length_replicate,pause,Tally.Op.change] <;> omega

theorem slots (n d : Nat) (h : d≤n) :
    (field n (n-d)).length=n ∧
      First (input (field n (n-d))) (strike n d) := by
  obtain ⟨a,b⟩ := fieldValue n (n-d) (by omega)
  have g := hits (field n (n-d)) d (by omega)
  rw [a] at g
  exact ⟨a,g⟩

theorem shift (n d e : Nat) (lo : d≤e) (hi : e≤n) :
    strike n d=strike n e+116104*(e-d) := by unfold strike time;omega

theorem arrival (n i j : Nat) (a : i≤2*n) (b : j≤2*n) :
    seen (input (field n i++field n (2*n-j))) ↔ i≤j := by
  rw [verdict,plus,(fieldValue n i a).2,(fieldValue n _ (by omega : 2*n-j≤2*n)).2]
  omega

theorem distinguish {S : Type} (n : Nat) (start : S) (read : S → Bool → S) (done : S → Bool)
    (ok : ∀ w : Block,w.length=2*n →
      (done ((patch w).foldl read start)=true ↔ seen (input w)))
    (i j : Nat) (hi : i≤2*n) (hj : j≤2*n)
    (z : (front n (field n i)).foldl read start=(front n (field n j)).foldl read start) :
    i=j := by
  have pred (u v : Nat) (g : u≤2*n) (e : v≤2*n) :
      done ((rear n (field n (2*n-v))).foldl read
        ((front n (field n u)).foldl read start))=true ↔ u≤v := by
    have a := (fieldValue n u g).1
    have b := (fieldValue n (2*n-v) (by omega)).1
    have p := ok (field n u++field n (2*n-v)) (by rw [List.length_append];omega)
    rwa [split _ _ n a b,List.foldl_append,arrival n u v g e] at p
  have a := (pred i i hi hi).mpr (Nat.le_refl _)
  have b := (pred j j hj hj).mpr (Nat.le_refl _)
  rw [z] at a
  rw [←z] at b
  exact Nat.le_antisymm ((pred i j hi hj).mp b) ((pred j i hj hi).mp a)

theorem states (n k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ w : Block,w.length=2*n →
      (done ((patch w).foldl read start)=true ↔ seen (input w))) : 2*n+1≤k := by
  let f (i : Nat) := (front n (field n i)).foldl read start
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => (f i).val) _ _ (fun i _ => (f i).isLt)
  exact fun i j hi hj e => distinguish n start read done ok i j (by omega) (by omega) (Fin.ext e)

theorem nonregular (k : Nat) (start : Fin k) (read : Fin k → Bool → Fin k) (done : Fin k → Bool)
    (ok : ∀ w : Block,done ((patch w).foldl read start)=true ↔ seen (input w)) : False := by
  have h := states k k start read done fun w _ => ok w
  omega

end Rule30.Quad.Glider.Threshold
