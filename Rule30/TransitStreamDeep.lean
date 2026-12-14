import Rule30.TransitStreamSuffix
import Rule30.TransitFrontRays

/-!
A single finite nonempty seed launches this gate on an unbounded
sequence of physical pairs. At the odd multiples of each dyadic
delay the boundary of that interval is high and the whole gap is
blank. The gate writes B XOR C at the deeper of the two sites.
Preparing either input differently leaves the launches untouched.
-/
namespace Rule30.Transit.Stream.Deep
open Center (Edge)
open Ruler (frame)
open Front (Rays)

def delay (a d : Int) := (a-d-1).toNat/2
def launch (p i k : Nat) := p*2^(i+1)*k+p*2^i

variable {x y : Row} {a d : Int} {p i : Nat} {r : Nat → Int}

theorem align (far : d+3≤a) :
    port (d-2) (delay a d)=a ∨ port (d-2) (delay a d)+1=a := by
  unfold port delay
  omega

theorem start (h : Rays x p r) (e : Edge x a) (far : r i+3≤a)
    (same : ∀ j≥r i, y j=x j) (k : Nat) :
    let w := frame y (launch p i k)
    w (r i)=true ∧ ∀ j>r i, w j=x j := by
  dsimp only
  have g := Ruler.same same (launch p i k)
  have l := h.lower i
  have z (j : Int) (hi : r i≤j) : frame x (p*2^(i+1)*k) j=x j := by
    simpa only [Nat.zero_add,Ruler.origin] using
      h.right (i+1) 0 k (j:=j) (by omega)
  constructor
  · rw [g _ (by omega),launch,h.flip,z _ (by omega),e.2 _ (by omega)]
    rfl
  intro j hi
  rw [g _ (by omega),launch,(h.shift i _).2 _ hi,z _ (by omega)]

theorem aperture (h : Rays x p r) (e : Edge x a) (far : r i+3≤a)
    (same : ∀ j≥r i, y j=x j) (k : Nat) :
    let w := frame y (launch p i k)
    let s := delay a (r i)
    Ready w (r i-2) s ∧
    (w (port (r i-2) s) || w (port (r i-2) s+1))=true := by
  obtain ⟨b,g⟩ := start h e far same k
  have c := align far
  dsimp only
  constructor
  · refine ⟨by unfold delay;omega,by rwa [Int.sub_add_cancel],?_⟩
    intro j lo hi
    rw [g _ (by omega),e.2 _ (by omega)]
  have z : frame y (launch p i k) a=true := (g _ (by omega)).trans e.1
  rcases c with c|c
  · rw [c,z];simp
  rw [c,z];simp

theorem gate (h : Rays x p r) (e : Edge x a) (far : r i+3≤a)
    (same : ∀ j≥r i, y j=x j) (k : Nat) :
    let s := delay a (r i)
    let w := frame y (launch p i k)
    let v := frame y (launch p i k+(s+2))
    v (r i-2) = (w (r i-2) ^^ w (r i-1)) ∧
    v (r i-1) = ((w (r i-1) ^^ parity s) ^^ w (port (r i-2) s)) := by
  obtain ⟨q,g⟩ := aperture h e far same k
  have t := q.execute
  simp only [cells,op,show r i-2+1=r i-1 by omega,g,Bool.and_true] at t
  dsimp only
  rw [Ruler.add y (launch p i k)]
  refine ⟨?_,congrArg Prod.snd t⟩
  exact (congrArg Prod.fst t).trans
    ((show ∀ b c d : Bool, ((b ^^ d) ^^ (c ^^ d))=(b ^^ c) by decide) _ _ _)

def put (x : Row) (i : Int) (b : Bool) : Row := fun j => if j=i then b else x j

theorem set (x : Row) (i : Int) (b : Bool) (t : Nat) :
    ∃ v, frame (put x i v) t i=b := by
  by_cases e : frame x t i=b
  · have f : put x i (x i)=x := by
      funext j
      by_cases h : j=i <;> simp [put,h]
    exact ⟨x i,by rw [f,e]⟩
  have z : Rightmost (put x i (!x i)) x i :=
    ⟨by simp [put],fun j hi => by simp [put,Int.ne_of_gt hi]⟩
  exact ⟨!x i,(show ∀ u v b : Bool, u≠v → v≠b → u=b by decide) _ _ _
    (Ruler.front z t).1 e⟩

/-- One can prescribe both literal inputs on any chosen visit by
initially changing just these same two addresses. -/
theorem supply (x : Row) (d : Int) (t : Nat) (b c : Bool) :
    ∃ y : Row, (∀ j, j≠d-2 → j≠d-1 → y j=x j) ∧ cells (frame y t) (d-2)=(b,c) := by
  obtain ⟨v,h⟩ := set x (d-1) c t
  obtain ⟨u,g⟩ := set (put x (d-1) v) (d-2) b t
  let y := put (put x (d-1) v) (d-2) u
  have eq : ∀ j≥d-1, y j=put x (d-1) v j := fun j hj => by
    unfold y
    rw [put,if_neg (show ¬j=d-2 by omega)]
  refine ⟨y,fun j l r => by simp [y,put,l,r],?_⟩
  rw [cells,show d-2+1=d-1 by omega,Ruler.same eq t (d-1) (by omega),h]
  exact congrArg (fun z => (z,c)) g

/-- The unmodified orbit itself contains recurring gates arbitrarily
far to the left in the frame, with no precomputed program of delays. -/
theorem unbounded (h : Rays x p r) (e : Edge x a) (j : Int) :
    ∃ i, r i<j ∧ r i+3≤a ∧ ∀ k,
      frame x (launch p i k+(delay a (r i)+2)) (r i-2) =
        (frame x (launch p i k) (r i-2) ^^ frame x (launch p i k) (r i-1)) := by
  let i := (r 0-j+1).toNat+(r 0-a+3).toNat
  have m := h.upper i
  have f : r i+3≤a := by unfold i at *;omega
  exact ⟨i,by unfold i at *;omega,f,fun k => (gate h e f (fun _ _ => rfl) k).1⟩

end Rule30.Transit.Stream.Deep
