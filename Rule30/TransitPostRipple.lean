import Rule30.TransitPostReach

/-!
A single packet format for all depths. Neither the sender nor the
detector needs to know the first set digit in the loaded register.
At the first nonzero crossing the unconsumed digits are recoverable
from the same raw addresses without knowing the payload or suffix.
-/
namespace Rule30.Transit.Post.Ripple
open Signal (Code First Reaches alarm scan index delay top)
open Ruler (frame)
open Arithmetic (Tape Agree)

def send (n k : Nat) (b : Bool) (x : Row) := load (packet n false b x) k

def start (n k : Nat) (b : Bool) (x : Row) := frame (send n k b x) n

structure Set (w : Tape) (i : Nat) : Prop where
  low : ∀ j, j<i → w j=false
  bit : w i=true

variable {x : Row} {n k i m : Nat} {b : Bool} {w : Tape}

theorem code (le : 4≤n) (even : n%2=0) (k : Nat) (b : Bool) (x : Row) :
    Code (start n k b x) b := by
  have m : West.Wait.Message (send n k b x) n b :=
    loaded (packet.ok n (by omega) false b x) k
  have odd : start n k b x 15=b := m.arrival.2
  have z : start n k b x 16=false := by
    cases b
    · have a : send n k false x (14+2*n)=false := by
        rw [send,load,if_neg (by omega),packet,if_neg (by omega),
          if_neg (by omega),if_pos rfl]
        rfl
      exact (alternative m even).trans (by rw [a,Bool.false_and])
    exact low_neighbor m
  refine ⟨odd,by rw [odd,z,Bool.or_false],?_⟩
  rw [z,Bool.false_or]
  cases b
  · exact extra m le
  have a : send n k true x (15+2*n)=true := by
    rw [send,load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos rfl]
  have c : send n k true x (16+2*n)=true := by
    rw [send,load,if_neg (by omega),packet,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos rfl]
    rfl
  exact (outer m even).trans (by rw [a,c];simp)

theorem memory (le : 2≤n) (k : Nat) (b : Bool) (x : Row) (j : Int) (l : j<15) :
    start n k b x j=if j<14 then frame marker (k+n) j else false := by
  rw [start,send]
  split
  next q => exact waiting (packet.ok _ le _ _ _) k n (by omega) j q
  next q =>
    rw [show j=14 by omega]
    exact (loaded (packet.ok _ le _ _ _) k).arrival.1

theorem arrives (le : 2≤n) (h : Set (idle n k) i) (b : Bool) (x : Row) :
    First (start n k b x) (ray i) := by
  have u := below i
  refine ⟨⟨by omega,fun j l a => ?_⟩,?_⟩
  · rw [memory le k b x j a]
    split
    next p => exact cleared h.low j l p
    rfl
  rw [memory le k b x _ (by omega),if_pos u]
  exact h.bit

theorem initialized (le : 2≤n) (h : Set w i) (lt : i<m) (b : Bool) (x : Row) :
    Set (idle n (input n w m)) i ∧ First (start n (input n w m) b x) (ray i) := by
  have u : Agree m (idle n (input n w m)) w := decode.reads (idle.digital _) _ _
  have z : Set (idle n (input n w m)) i :=
    ⟨fun j l => (u j (by omega)).trans (h.low j l),(u i lt).trans h.bit⟩
  exact ⟨z,arrives le z b x⟩

theorem ripple (le : 4≤n) (even : n%2=0) (h : Set w i) (lt : i<m) (b : Bool) (x : Row) :
    let k := input n w m
    let y := send n k b x
    let z := start n k b x
    let s := index (ray i)
    (∀ t, t<n → frame y t 14=true) ∧ frame y n 14=false ∧
      (∀ j, j≤i → frame y (n+delay (ray j)) (ray j)=(w j ^^ b)) ∧
      (∀ u, u<s → alarm z u=false) ∧ alarm z s=true ∧
      scan z s 17= !b ∧ ((scan z s 16 == scan z s 17)=true ↔ ray i=top s) := by
  let k := input n w m
  have l : 2≤n := by omega
  have p := loaded (packet.ok n l false b x) k
  have f := (initialized l h lt b x).2
  have c := code le even k b x
  refine ⟨p.before,p.arrival.1,fun j a => ?_,c.contact f⟩
  have r : ray i≤ray j := by
    rcases Nat.eq_or_lt_of_le a with e|u
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (rays.earlier u)
  have z := below j
  rw [Ruler.add]
  have hit := c.prefix f _ r (by omega)
  rw [memory l _ _ _ _ (by omega),if_pos z] at hit
  exact hit.trans (congrArg (· ^^ b) (decode.reads (idle.digital n) w m j (by omega)))

theorem untouched (le : 2≤n) (h : Set (idle n k) i) (b d : Bool) (x y : Row)
    (t : Nat) (l : t≤delay (ray i)) (j : Int) (a : j<ray i) :
    frame (start n k b x) t j=frame (start n k d y) t j :=
  (arrives le h b x).shield (fun _ u => by rw [memory le _ _ _ _ u,memory le _ _ _ _ u]) _ l _ a

def before (n i : Nat) :=
  bank (packet n false false (fun _ => false)) (n+delay (ray i))

def reference (i : Nat) : Tape := fun j => decide (j=i)

def decodeRest (n i : Nat) (observed : Tape) :=
  let f := before n i
  convert f (idle n) (fun j =>
    if j≤i then f (input n (reference i) (i+1)) j else observed j)

/-- Only higher cells and the detected depth are needed. -/
theorem restored (le : 2≤n) (h : Set w i) (lt : i<m) (b : Bool) (x : Row) :
    let z := send n (input n w m) b x
    let observed := fun j => frame z (n+delay (ray i)) (ray j)
    Agree m (decodeRest n i observed) w := by
  let k := input n w m
  let r := input n (reference i) (i+1)
  let f := before n i
  let observed : Tape := fun j => frame (send n k b x) (n+delay (ray i)) (ray j)
  have ok : Agree m (idle n k) w := decode.reads (idle.digital _) _ _
  have v := (initialized le h lt b x).1
  have e : Agree (i+1) (idle n r) (idle n k) := by
    intro j l
    rw [show idle n r j=reference i j from decode.reads (idle.digital n) _ _ _ l,ok j (by omega),reference]
    rcases Nat.eq_or_lt_of_le (show j≤i by omega) with eq|u
    · simp [eq,h.bit]
    simp [Nat.ne_of_lt u,h.low _ u]
  have a : Agree (i+1) (f r) (f k) :=
    ((digital _ _).prefix_mod _ _ _).mpr (((idle.digital n).prefix_mod _ _ _).mp e)
  have eq : (fun j => if j≤i then f r j else observed j)=f k := by
    funext j
    split
    next l => exact a j (by omega)
    next l =>
      unfold observed f before bank
      rw [Ruler.add,Ruler.add]
      exact untouched le v b false x (fun _ => false) _ (Nat.le_refl _) _ (rays.earlier (by omega))
  change Agree m (convert f (idle n) (fun j => if j≤i then f r j else observed j)) w
  rw [eq,convert.spec (show Ruler.Tapped.Flow.Digital f from digital _ _) (idle.digital n)]
  exact ok

end Rule30.Transit.Post.Ripple
