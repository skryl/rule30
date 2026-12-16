import Rule30.CopperBack
import Rule30.CompassQueueSpliceRun

/-! The same left background certifies that Queue's moving
strobe has a changed ray at every dyadic offset. The lower
bound here is chosen for a simple proof, not for efficiency. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)

theorem distinct (u v : Nat) (h : ∀ i<13, clock (u+i)=clock (v+i)) :
    u%13=v%13 := by
  have g : ∀ a b : Fin 13, (∀ i : Fin 13, clock (a.val+i.val)=clock (b.val+i.val)) →
      a.val=b.val := by decide +kernel
  refine g ⟨u%13,by omega⟩ ⟨v%13,by omega⟩ (fun i => ?_)
  have e := h i.val i.isLt
  simp only [clock] at *
  rwa [show (u%13+i.val)%13=(u+i.val)%13 by omega,
      show (v%13+i.val)%13=(v+i.val)%13 by omega]

theorem coast {x : Row} {d : Int} {p : Nat} (h : Lower x d p) (n : Nat) :
    Lower (run x n) (d-41*↑n) (p+2*n) := by
  induction n with
  | zero => simpa [run]
  | succ n ih =>
    rw [show d-41*↑(n+1:Nat)=d-41*↑n-41 by omega,
      show p+2*(n+1)=p+2*n+1+1 by omega]
    exact ih.west.next ih.behind

theorem stretch {x : Row} {lo hi : Int} {t : Nat}
    (e : ∀ j, lo≤j → j≤hi → frame x t j=x j)
    (m : Nat) (i : Int) (l : lo≤i) (u : i+2*↑(m*t)≤hi) :
    frame x (m*t) i=x i := by
  induction m with
  | zero => rw [Nat.zero_mul,Ruler.origin]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm,Ruler.add]
    rw [Nat.succ_mul] at u
    exact (show frame (frame x t) (m*t) i=frame x (m*t) i from
      light_cone (fun j a b => e j (by omega) (by omega))).trans (ih (by omega))

def bottom (d : Int) (t : Nat) := d-41*↑(42*t+13:Nat)

theorem slips {x : Row} {d : Int} {p t : Nat} (h : Lower x d p)
    (a : t%13≠0) :
    ¬∀ i, bottom d t≤i → i≤d → frame x t i=x i := by
  intro e
  have z := coast h (41*t)
  have f : (p+2*(41*t))%13=(p+42*t)%13 := by
    apply distinct
    intro i hi
    have v := stretch e 41 (d-41*↑(42*t+i:Nat)) (by unfold bottom;omega) (by omega)
    rw [frame,show d-41*↑(42*t+i:Nat)+↑(41*t:Nat)=d-41*↑(41*t:Nat)-41*↑i by omega,
      (Coupler.downstream z i).current,(Coupler.downstream h _).current] at v
    rwa [Nat.add_assoc p (42*t)]
  omega

end Rule30.Copper
