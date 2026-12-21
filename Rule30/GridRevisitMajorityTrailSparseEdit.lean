import Rule30.GridRevisitMajorityTrailSparseWest
import Rule30.BobbinRelayRecPhysical

/-!
At any scheduled contact one physical flip acts on all later reports. Even the waiting western receiver is restored unchanged at each later contact in the edited run.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

open ForwardLoom.Bobbin.Relay

def swapped (f : Data) : Data := fun i=>if i=0 then !(f 0) else f i

def intervene (x : Row) (t : Nat) : Row :=
  let y:=Rec.trial x t (↑t) (!(Rule30.run x t (↑t)))
  fun i=>y (↑t+i)

variable {w : Nat} {f : Data}

theorem parity_not (f : Data) (k : Nat) : parity (swapped f) k= !parity f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parity,parity,ih,show swapped f (k+1)=f (k+1) by simp [swapped]]
    exact (by decide : ∀a b : Bool,((!a) ^^ b)= (!(a ^^ b))) _ _

theorem eastern (q : Clock) (f : Data) (s : Row) (t : Nat) (z : 0<i) :
    frame (wire q f s) t i=frame (wire q (swapped f) s) t i := by
  apply agree
  intro j l _
  have a : pin q 0=0 := by simp [pin,date]
  rw [wire,wire,if_neg (by omega),if_neg (by omega)]
  unfold swapped
  rw [flip,if_neg (by omega)]

theorem equivalent (w : Nat) (f : Data) (s : Row) (k : Nat)
    (i : Int) (z : -↑w≤i) :
    intervene (wire (clock w) f s) (date (clock w) k) i=
      frame (wire (clock w) (swapped f) s) (date (clock w) k) i := by
  obtain ⟨a,b⟩:=gate w f s k
  obtain ⟨c,d⟩:=gate w (swapped f) s k
  by_cases e : i=0
  · subst i
    simp only [intervene,Rec.trial]
    rw [c,parity_not,←a,frame,Int.add_zero,Int.zero_add,if_pos rfl]
  simp only [intervene,Rec.trial]
  rw [if_neg (by omega),Int.add_comm _ i]
  change frame _ _ i=_
  by_cases l : i<0
  · rw [b i z l,d i z l]
  exact eastern _ _ _ _ (by omega)

theorem ongoing (w : Nat) (f : Data) (s : Row) (k n : Nat) (l : k≤n) :
    let y:=intervene (wire (clock w) f s) (date (clock w) k)
    let t:=date (clock w) n-date (clock w) k
    frame y t 0= !parity f n ∧ ∀i : Int,-↑w≤i → i<0 → frame y t i=s i := by
  dsimp only
  have a : date (clock w) k≤date (clock w) n := by
    by_cases e : k=n
    · rw [e];exact Nat.le_refl _
    exact Nat.le_of_lt (strict _ (by omega))
  have eq := Ruler.same (equivalent w f s k) (date (clock w) n-date (clock w) k)
  rw [←Ruler.add,Nat.add_sub_cancel' a] at eq
  obtain ⟨p,v⟩:=gate w (swapped f) s n
  exact ⟨(eq _ (by omega)).trans (p.trans (parity_not f n)),fun i j u=>(eq i j).trans (v i j u)⟩

end Rule30.Grid.Revisit.Majority.Trail.Sparse
