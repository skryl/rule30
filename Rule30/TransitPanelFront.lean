import Rule30.TransitPanelTransfer
import Rule30.TransitPanelSync
import Rule30.TransitFrontRays

/-!
Every sufficiently far ray of a nonempty finite row supports the
complete instruction library. The period can be any positive return
time of the cells strictly to its right. In particular every far
carry ray admits its own natural visit clock.
-/
namespace Rule30.Transit.Panel
open Ruler
open Center (Edge)
open Front (Rays)

def Far (a j : Int) := j+1410048≤a

variable {x : Row} {a j b : Int} {p : Nat} {r : Nat → Int}

private theorem incoming (e : Edge x a) (f : Far a j) :
    ∃ t w : Nat, j+2*t=a+w ∧ Driven (frame x t) j w := by
  let k := ((a-j+1)/2).toNat
  have late : 705024≤k := by unfold Far at f;unfold k;omega
  obtain ⟨q,h⟩ := synchronized e late
  let d := (16-q%16)%16
  let t := k+d
  let w := (j+2*t-a).toNat
  have align : j+2*t=a+w := by unfold w t k;omega
  have small : w<32 := by unfold w t k d;omega
  refine ⟨t,w,align,small,fun u lt => ?_⟩
  have copy := h.after e (Nat.le_refl _) (d+u)
  have eq : wall (q+(d+u))=wall u := by
    rw [wall,wall,show (q+(d+u))%16=u%16 by unfold d;omega]
  have cap : w+2*u+2<width := by unfold width;unfold Packed.ticks at lt;omega
  unfold Fit at copy
  rw [eq] at copy
  rw [← add,show t+u=k+(d+u) by unfold t;omega]
  constructor
  · rw [← copy _ (by omega),frame]
    congr 1
    unfold t at align
    omega
  rw [← copy _ cap,frame]
  congr 1
  unfold t at align
  omega

theorem long (e : Edge x a) (f : Far a j) (h : Matches (frame x p) x j) (pos : 0<p) :
    Packed.ticks≤p := by
  have u : a-2*p≤j := by
    apply Classical.byContradiction
    intro q
    have v := h (a-2*p) (by omega)
    rw [frame,show a-2*p+p=a-p by omega,(e.after p).1,e.2 _ (by omega)] at v
    contradiction
  unfold Far at f
  unfold Packed.ticks
  omega

def Placed (x : Row) (a j : Int) (p : Nat) (s : Port) (t : Nat) :=
  s.x=frame x t ∧ s.j=j ∧ s.p=p ∧ j+2*t=a+s.r

theorem place (e : Edge x a) (f : Far a j) (h : Matches (frame x p) x j) (pos : 0<p) :
    ∃ s t, Placed x a j p s t := by
  obtain ⟨t,w,eq,u⟩ := incoming e f
  have ret := h.time t
  rw [← add,Nat.add_comm,add] at ret
  exact ⟨⟨frame x t,j,w,p,u,ret,long e f h pos⟩,t,rfl,rfl,rfl,eq⟩

theorem every (e : Edge x a) (f : Far a j) (stop : ∀ k>b, x k=false) :
    ∃ n s t, Placed x a j (2^n) s t := by
  obtain ⟨r,h,_⟩ := Front.finite e stop 1 (by decide)
  let n := (r 0-j).toNat
  have lo : r n≤j := by have := h.upper n;unfold n at *;omega
  refine ⟨n,place e f ?_ (Nat.two_pow_pos _)⟩
  have v := h n
  rw [Nat.one_mul] at v
  exact fun k u => v.2 k (by omega)

theorem level (e : Edge x a) (h : Rays x p r) (i : Nat) (f : Far a (r i)) :
    ∃ s t, Placed x a (r i) (p*2^i) s t := by
  apply place e f (h i).2
  have z := (h i).1
  apply Classical.byContradiction
  intro k
  rw [show p*2^i=0 by omega,origin] at z
  contradiction

theorem growing (e : Edge x a) (h : Rays x p r) (u : Nat) :
    ∃ i s t, u≤i ∧ Placed x a (r i) (p*2^i) s t := by
  let i := u+(r 0-a+1410048).toNat
  have f : Far a (r i) := by have := h.upper i;unfold Far;unfold i at *;omega
  obtain ⟨s,t,v⟩ := level e h i f
  exact ⟨i,s,t,by unfold i;omega,v⟩

end Rule30.Transit.Panel
