import Rule30.HiddenIndexJoin

/-!
Slots 0,1,... occupy 390 sites each. In each slot a stored bit
controls tiles 4 and 5. The optional query acts only on three
different cells of tile 5. The carriers on both sides are fixed.
-/
namespace Rule30.HiddenIndex
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

def tag (f : Data) (q : Int) :=
  if 0≤q ∧ (q%15=4 ∨ q%15=5) then f (q.toNat/15) else false

def store (f : Data) := braid (tag f) 0

def query (f : Data) (k : Nat) (b : Bool) (i : Int) :=
  store f i ^^ pulse false b (i-390*↑k)

theorem none (f : Data) (k : Nat) : query f k false=store f := by
  funext i
  simp [query,stencil]

theorem marks (f : Data) (k : Nat) (i : Int) :
    query f k true i≠store f i ↔
      i=390*↑k+135 ∨ i=390*↑k+138 ∨ i=390*↑k+139 := by
  rw [query,stencil,show ∀ x y : Bool, (x ^^ y)≠x ↔ y=true by decide]
  simp
  omega

def earlier (f : Data) (k : Nat) : Data :=
  fun n => if n%5=3 ∧ n/5<k then f (k-1-n/5) else false

def later (f : Data) (k : Nat) (q : Int) := tag f (q+15*↑k)

theorem shift (f : Data) (k : Nat) (i : Int) :
    store f (i+390*↑k)=braid (later f k) 0 i := by
  rw [store,braid,braid,later,show (i+390*↑k)/26=i/26+15*↑k by omega,
    lane,lane,show (i+390*↑k)%26=i%26 by omega]

theorem past (f : Data) (k : Nat) (q : Int) (l : q<0) :
    later f k q=tags (earlier f k) q := by
  unfold later tag tags earlier
  split <;> split <;> (try split) <;> first | rfl | omega | (congr 1;omega)

theorem middle (f : Data) (k : Nat) (q : Int) (l : 0≤q) (r : q≤5) :
    later f k q=if q=4 ∨ q=5 then f k else false := by
  unfold later tag
  split <;> split <;> first | rfl | omega | (congr 1;omega)

theorem front (f : Data) (k : Nat) (i : Int) (h : i<140) :
    store f (i+390*↑k)=seed (earlier f k) (f k) false i := by
  rw [shift,seed,braid,braid,labels_eq,stencil]
  by_cases l : i<0
  · rw [if_pos l,past _ _ _ (by omega)]
    simp [show i≠128 by omega,show i≠129 by omega]
  rw [if_neg l,middle _ _ _ (by omega) (by omega)]
  have bits : ∀ b : Bool, ∀ j : Fin 140,
      lane (if (↑j.val:Int)/26=4 ∨ (↑j.val:Int)/26=5 then b else false) 0 j.val =
      (lane false 0 j.val ^^ ((b && decide ((↑j.val:Int)=128 ∨ (↑j.val:Int)=129)) ^^
        (false && decide ((↑j.val:Int)=135 ∨ (↑j.val:Int)=138 ∨ (↑j.val:Int)=139)))) := by
    decide +kernel
  have z := bits (f k) ⟨i.toNat,by omega⟩
  simpa only [show (↑i.toNat:Int)=i by omega] using z

theorem load (f : Data) (k : Nat) (b : Bool) :
    query f k b = move (39*k) (join (earlier f k) (f k) b (later f k)) := by
  funext j
  let i := j-390*↑k
  rw [query,move,show j-10*↑(39*k:Nat)=i by unfold i;omega,
    show j-390*↑k=i from rfl,show j=i+390*↑k by unfold i;omega,join]
  split
  · rename_i l
    rw [front _ _ _ l,seed,seed,stencil,stencil,stencil]
    simp
  rename_i l
  rw [shift,stencil]
  simp [show i≠135 by omega,show i≠138 by omega,show i≠139 by omega]

end Rule30.HiddenIndex
