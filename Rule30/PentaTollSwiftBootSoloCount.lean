import Rule30.PentaTollSwiftBootSoloGrow

/-! The growing queue reads a delimiter followed by a unary count.
Each generation preserves the delimiter and adds one high. The
block condition and the actual ordered pickup condition are
equivalent for all initial counts and all numbers of generations. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
open FIFO (segment)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def word (n : Nat) := false::List.replicate n true
def cut (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cut m n+(m+n+1)
def Round (x : Row) (m n : Nat) :=
  segment (seen x) (cut m n) (m+n+1)=word (m+n)
def Complete (x : Row) (m n : Nat) := ∀k,k<n → Round x m k
def Ordered (x : Row) (m n : Nat) := Valid x (word m) 0 (cut m n)

theorem size (n : Nat) : (word n).length=n+1 := by simp [word]

theorem grow (n : Nat) : (word n).flatMap expand=word (n+1) := by
  have f (k : Nat) : (List.replicate k true).flatMap expand=List.replicate k true := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.flatMap_cons,ih];rfl
  rw [word,List.flatMap_cons,f,word,List.replicate_succ]
  rfl

theorem monotone (m : Nat) {j k : Nat} (l : j≤k) : cut m j≤cut m k := by
  induction k with
  | zero => rw [show j=0 by omega];omega
  | succ k ih =>
    by_cases e : j=k+1
    · rw [e];omega
    have := ih (by omega)
    rw [cut]
    omega

theorem strictly (m : Nat) {j k : Nat} (l : j<k) : cut m j<cut m k := by
  have := monotone m (show j+1≤k by omega)
  rw [cut] at this
  omega

theorem unbounded (m n : Nat) : n≤cut m n := by
  induction n with
  | zero => omega
  | succ n ih => rw [cut];omega

variable {x : Row} {m n : Nat}

theorem completeSucc (x : Row) (m n : Nat) :
    Complete x m (n+1) ↔ Complete x m n ∧ Round x m n := by
  constructor
  · exact fun h=>⟨fun j u=>h j (by omega),h n (by omega)⟩
  rintro ⟨h,g⟩ k l
  by_cases t : k=n
  · rwa [t]
  exact h k (by omega)

theorem generations (h : Live x) (m n : Nat) :
    (Ordered x m n ↔ Complete x m n) ∧
    (Ordered x m n → pending x (word m) (cut m n)=word (m+n)) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨fun _ k t=>by omega,fun _ j _ t=>by rw [cut] at t;omega⟩
    exact fun _=>rfl
  | succ n ih =>
    have single (v : Ordered x m n) :
        (Valid x (word m) (cut m n) (m+n+1) ↔ Round x m n) ∧
        (Valid x (word m) (cut m n) (m+n+1) →
          pending x (word m) (cut m (n+1))=word (m+(n+1))) := by
      have r := block h (word (m+n)) [] (show pending x (word m) (cut m n)=_ by
        rw [List.append_nil];exact ih.2 v)
      rw [size,List.nil_append,grow] at r
      exact r
    rw [Ordered,cut,append,completeSucc]
    constructor
    · exact ⟨fun ⟨v,u⟩=>⟨ih.1.mp v,(single v).1.mp u⟩,
        fun ⟨v,u⟩=>⟨ih.1.mpr v,(single (ih.1.mpr v)).1.mpr u⟩⟩
    exact fun ⟨v,u⟩=>(single v).2 u

theorem Ordered.snapshot (h : Live x) (v : Ordered x m n) (k : Nat) (l : k≤n) :
    pending x (word m) (cut m k)=word (m+k) := by
  apply (generations h m k).2
  intro j t r
  have := monotone m l
  exact v j t (by omega)

theorem Ordered.queue (h : Live x) (v : Ordered x m n) (k : Nat) (l : k≤n) :
    let q := pending x (word m) (cut m k)
    q.head?=some false ∧ q.length=m+k+1 := by
  dsimp only
  rw [v.snapshot h k l,size]
  exact ⟨rfl,rfl⟩

theorem Ordered.delimiter (h : Live x) (v : Ordered x m n) (k : Nat) (l : k<n) :
    seen x (cut m k)=false := by
  have g := v (cut m k) (by omega) (by have := strictly m l;omega)
  rw [v.snapshot h k (by omega),word,List.head?_cons,Option.some.injEq] at g
  exact g.symm

theorem Ordered.infinite (h : Live x) (m : Nat) :
    (∀j,(pending x (word m) j).head?=some (seen x j)) ↔ ∀k,Round x m k := by
  constructor
  · intro g k
    exact (generations h m (k+1)).1.mp (fun j _ _=>g j) k (by omega)
  intro g j
  exact (generations h m (j+1)).1.mpr (fun k _=>g k) j (by omega)
    (by have := unbounded m (j+1);omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Grow
