import Rule30.TransitPostSignal

/-!
At the first live address the detector's third cell reads the
complement of the operand. The other two locate the address within
the pair. Through that tick every cell farther left has a trajectory
independent of the operand and the continuation of its packet.
-/
namespace Rule30.Transit.Post.Signal
open Ruler (frame)

def index (j : Int) := (14-j).toNat/2
def delay (j : Int) := index j+1

structure Reaches (x : Row) (j : Int) : Prop where
  room : j<15
  blank : ∀ k : Int, j<k → k<15 → x k=false

structure First (x : Row) (j : Int) : Prop extends Reaches x j where
  hit : x j=true

variable {x y : Row} {b : Bool} {j : Int}

theorem reaches (r : Reaches x j) :
    Clear x (index j) ∧ (j=top (index j) ∨ j=low (index j)) := by
  have := r.room
  unfold index top low
  exact ⟨fun k l h => r.blank k (by omega) h,by omega⟩

theorem Reaches.prior (r : Reaches x j) {t : Nat} (l : t<delay j) :
    frame x t j=x j := by
  have g : Link.Quiet x j t := by
    intro k a u
    apply r.blank _ a
    unfold delay index at l
    omega
  exact g.hold (Nat.le_refl _)

theorem Code.cross (h : Code x b) (r : Reaches x j) :
    frame x (delay j) j=(x j ^^ b) := by
  obtain ⟨c,p⟩ := reaches r
  obtain ⟨z,y,_⟩ := h.subtract c
  rcases p with a|a
  · rw [scan,show (16:Int)-2*↑(index j+1:Nat)=j by unfold top at a;omega,← a] at z
    exact z
  have e : x (top (index j))=false := by
    apply r.blank
    · unfold top low at *;omega
    unfold top;omega
  rw [scan,show (15:Int)-2*↑(index j+1:Nat)=j by unfold low at a;omega,
    upper,← a,e] at y
  simpa using y

theorem Code.contact (h : Code x b) (r : First x j) :
    (∀ u, u<index j → alarm x u=false) ∧ alarm x (index j)=true ∧
      scan x (index j) 17= !b ∧
      ((scan x (index j) 16 == scan x (index j) 17)=true ↔ j=top (index j)) := by
  obtain ⟨c,p⟩ := reaches r.toReaches
  obtain ⟨z,d⟩ := h.detect c
  refine ⟨fun u l => h.silent c l,?_,(h.subtract c).2.2,?_⟩
  · rw [z]
    rcases p with a|a <;> simp [← a,r.hit]
  rw [d]
  rcases p with a|a
  · simp [← a,r.hit]
  have ne : j<top (index j) := by unfold low top at *;omega
  rw [r.blank _ ne (by unfold top;omega)]
  simp [Int.ne_of_lt ne]

theorem First.shield (r : First x j) (e : ∀ k : Int, k<15 → x k=y k)
    (t : Nat) (l : t≤delay j) (k : Int) (m : k<j) :
    frame x t k=frame y t k := by
  have := r.room
  have a : j+2*delay j≤16 := by unfold delay index;omega
  have hist (u : Nat) (i : Int) (p : i+2*u<15) : frame x u i=frame y u i :=
    light_cone (fun _ _ hi => e _ (by omega))
  by_cases q : k+2*t<15
  · exact hist _ _ q
  have old : frame x (delay j-1) j=true :=
    (r.prior (t:=delay j-1) (by unfold delay;omega)).trans r.hit
  have d : k=j-1 := by omega
  have g : t=delay j-1+1 := by omega
  rw [d,g,West.tick,West.tick,Int.sub_add_cancel,
    hist _ (j-1) (by omega),← hist _ j (by omega),old]
  simp [localRule]

theorem Code.prefix (h : Code x b) (r : First x j) (k : Int) (m : j≤k) (l : k<15) :
    frame x (delay k) k=(x k ^^ b) :=
  h.cross ⟨l,fun a u v => r.blank a (by omega) v⟩

end Rule30.Transit.Post.Signal
