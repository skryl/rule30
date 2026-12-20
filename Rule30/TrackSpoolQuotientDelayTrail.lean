import Rule30.TrackSpoolQuotientDelaySpreadBoard

/-!
A moving bit holds until the nearest one to its east reaches it.
A gap of d places gives exactly ceil(d/2) ticks of storage, regardless
of everything behind the eastern one or beyond the stored bit.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def Gap (x : Row) (j : Int) (d : Nat) :=
  0<d ∧ x (j+↑d)=true ∧ ∀i : Nat,0<i → i<d → x (j+↑i)=false

def Read (x : Row) (j : Int) (r : Nat) (b : Bool) :=
  (∀t<r,frame x t j=b) ∧ frame x r j=(!b)

variable {x : Row} {j : Int} {r d : Nat} {b : Bool}

theorem Gap.shrink (h : Gap x j d) (g : 2<d) :
    frame x 1 j=x j ∧ Gap (frame x 1) j (d-2) := by
  obtain ⟨l,s,z⟩ := h
  have f (i : Nat) (a : i+2<d) : frame x 1 (j+↑i)=x (j+↑i) := by
    rw [HiddenTile.advance,Ruler.origin,localRule,
      show j+↑i+1=j+↑(i+1:Nat) by omega,show j+↑i+2=j+↑(i+2:Nat) by omega,
      z (i+1) (by omega) (by omega),z (i+2) (by omega) (by omega)]
    simp
  refine ⟨by simpa using f 0 (by omega),by omega,?_,?_⟩
  · rw [HiddenTile.advance,Ruler.origin,localRule,z (d-2) (by omega) (by omega),
      show j+↑(d-2:Nat)+2=j+↑d by omega,s]
    simp
  intro i p q
  rw [f _ (by omega),z _ p (by omega)]

theorem Gap.event (h : Gap x j d) : Read x j ((d+1)/2) (x j) := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    by_cases l : 2<d
    · obtain ⟨e,g⟩ := h.shrink l
      obtain ⟨u,v⟩ := ih (d-2) (by omega) g
      rw [show (d+1)/2=1+((d-2+1)/2) by omega]
      refine ⟨?_,by rw [Ruler.add,v,e]⟩
      intro t lt
      cases t with
      | zero => rw [Ruler.origin]
      | succ t => rw [Nat.add_comm t 1,Ruler.add,u t (by omega),e]
    have a := h.1
    have e : (x (j+1) || x (j+2))=true := by
      have v := h.2.1
      rcases (show d=1 ∨ d=2 by omega) with p|p
      · subst d;change x (j+1)=true at v;rw [v];rfl
      subst d;change x (j+2)=true at v;rw [v];simp
    rw [show (d+1)/2=1 by omega]
    refine ⟨fun t p => by rw [show t=0 by omega,Ruler.origin],?_⟩
    rw [HiddenTile.advance,Ruler.origin,localRule,e]
    simp

theorem Gap.edit (h : Gap x j d) (e : Bool) :
    Read (put x j e) j ((d+1)/2) e := by
  have k := h.1
  have g : Gap (put x j e) j d := by
    refine ⟨k,?_,?_⟩
    · rw [put,if_neg (by omega),h.2.1]
    intro i u v
    rw [put,if_neg (by omega),h.2.2 _ u v]
  have q := g.event
  rwa [show put x j e j=e by rw [put,if_pos rfl]] at q

theorem Read.unique {s : Nat} (h : Read x j r b) (f : Read x j s b) : r=s := by
  have q : b≠(!b) := by cases b <;> decide
  have a : ¬r<s := fun l => q ((f.1 r l).symm.trans h.2)
  have c : ¬s<r := fun l => q ((h.1 s l).symm.trans f.2)
  omega

end Rule30.TrackSpool.Quotient.Delay.Trail
