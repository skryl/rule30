import Rule30.GridRevisitMajorityTrailSparseWest

/-!
A width-two packet crossing a gap. An ordinary collision writes two nonlinear bits. Everything west of the collision is restored across a chosen reserve of cells.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

abbrev Digit := Bool × Bool
def sample (x : Row) (j : Int) : Digit := (x j,x (j+1))
def combine (a b : Digit) : Digit :=
  (a.1 ^^ (!a.2 && b.1), a.2 ^^ (b.1 || b.2))

theorem incoming (l : 0<t) (e : ∀i : Int,j+1<i → i<j+2*t → x i=false) :
    frame x (t-1) (j+2)=x (j+2*t) := by
  by_cases a : t=1
  · subst t
    rw [Nat.sub_self,Ruler.origin];rfl
  rw [meet (t:=t-1) (by omega) (fun i g r=>e i (by omega) (by omega)),
    show j+2+2*↑(t-1:Nat)=j+2*t by omega, e (j+2) (by omega) (by omega)]
  simp

theorem side (l : 0<t) (e : ∀i : Int,j+1<i → i<j+2*t → x i=false) :
    frame x t (j+1)=(x (j+1) ^^ (x (j+2*t) || x (j+2*t+1))) := by
  cases a : x (j+2*t)
  · have z : ∀i : Int,j+1<i → i<j+1+2*t → x i=false := by
      intro i g r
      by_cases b : i=j+2*t
      · rwa [b]
      exact e _ g (by omega)
    rw [meet l z,show j+1+2*t=j+2*t+1 by omega];simp
  have q := incoming l e
  have w : frame x (t-1) (j+1)=x (j+1) := hold (fun i g r=>e _ g (by omega))
  have u := next x (t-1) (j+1)
  rw [Nat.sub_add_cancel l,show j+1+1=j+2 by omega,q,a,w] at u
  exact u

theorem edge (l : 0<t) (e : ∀i : Int,j+1<i → i<j+2*t → x i=false)
    (eq : frame y t j=x j) (g : ∀i,i<j+2*t → x i=y i)
    (b : y (j+2*t)=false) :
    sample (frame x t) j=combine (sample x j) (sample x (j+2*t)) := by
  refine Prod.ext ?_ (side l e)
  have p : ∀i : Int,j+1<i → i<j+2*t → y i=false :=
    fun i a z=>(g i z).symm.trans (e i a z)
  have m := next y (t-1) j
  have u := next x (t-1) j
  have n : frame x (t-1) j=frame y (t-1) j := agree (fun i _ r=>g i (by omega))
  rw [Nat.sub_add_cancel l,eq,←n,hold (j:=j+1) (fun i a r=>p i a (by omega)),
    ←g (j+1) (by omega),incoming l p,b,Bool.or_false] at m
  rw [Nat.sub_add_cancel l,hold (j:=j+1) (fun i a r=>e i a (by omega)),incoming l e] at u
  change frame x t j=(x j ^^ (!x (j+1) && x (j+2*t)))
  rw [u,m]
  exact (by decide : ∀a b c : Bool,(a ^^ (b || c))=((a ^^ b) ^^ (!b && c))) _ _ _

variable {w : Nat}
def paired (w : Nat) := clock (w+1)

theorem moved (x : Row) (j : Int) (t : Nat) :
    frame (fun i=>x (i+1)) t j=frame x t (j+1) := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ t ih =>
    rw [next,next,ih,ih,ih,show j+2+1=j+1+2 by omega]

theorem wall (x : Row) (b : ∀i : Int,2*d+1<i → x i=false)
    (l : -↑w≤j) (r : j≤2*d) : frame x ((paired w).gap d) j=x j := by
  have u := wide (w+1) d (fun i=>x (i+1)) (fun i a=>b _ (by omega)) (j-1)
    (by omega) (by omega)
  dsimp only at u
  rw [moved,show j-1+1=j by omega] at u
  exact u

theorem collide (h : ∀i : Int,2*d+1<i → i<2*d+2*↑((paired w).gap d) → x i=false) :
    let t:=(paired w).gap d
    (∀i : Int,-↑w≤i → i<2*d → frame x t i=x i) ∧
      sample (frame x t) (2*d)=combine (sample x (2*d)) (sample x (2*d+2*t)) := by
  let y : Row := fun i=>if i≤2*d+1 then x i else false
  have b : ∀i : Int,2*d+1<i → y i=false := fun _ l=>if_neg (by omega)
  have g : ∀i : Int,i<2*d+2*↑((paired w).gap d) → x i=y i := by
    intro i l
    unfold y;split
    · rfl
    exact h i (by omega) l
  have l:=((paired w).law d).1
  dsimp only
  constructor
  · intro i z r
    rw [agree (x:=x) (y:=y) (j:=i) (t:=(paired w).gap d) (fun j _ a=>g j (by omega)),
      wall _ b z (by omega),←g _ (by omega)]
  exact edge l h (by rw [wall _ b (by omega) (by omega),←g _ (by omega)]) g (b _ (by omega))

end Rule30.Grid.Revisit.Majority.Trail.Sparse
