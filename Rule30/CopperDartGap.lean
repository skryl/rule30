import Rule30.CopperFuseResult
import Rule30.WatchHeadBoundary

/-! A rank on a blank western half-line always has a successor. Its gap is
bounded by four times the old toggle period, independently of the eastern tail. -/
namespace Rule30.Copper.Dart
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable {x : Row} {r : Int} {p : Nat}

def floorGap (x : Row) (r : Int) (p : Nat) :=
  Odometer.first (Copper.changes x r (p+p)) (4*p)

private theorem leading (h : Rightmost (frame x p) x r) :
    ∃ j, r≤j ∧ j≤r+2*↑p ∧ x j=true ∧ ∀i, r≤i → i<j → x i=false := by
  let w := fun i : Nat => x (r+↑i)
  let k := Odometer.first w (2*p)
  obtain ⟨l,v,e⟩ := Odometer.first_spec w (2*p)
  have b : k≤2*p := l
  have z : w k=true := by
    by_cases g : w k=true
    · exact g
    have g' := Bool.eq_false_iff.mpr g
    have u : k=2*p := e g'
    have a (i : Int) (s : r≤i) (l : i≤r+2*↑p) : x i=false := by
      by_cases q : i=r+↑k
      · rw [q];exact g'
      have f : w (i-r).toNat=false := v _ (by omega)
      rw [show w (i-r).toNat=x i by unfold w;congr 1;omega] at f
      exact f
    apply False.elim
    apply h.1
    have b (t : Nat) (i : Int) : run (fun _ => false) t i=false := by
      induction t generalizing i with
      | zero => rfl
      | succ t ih => rw [run,Rule30.step,ih,ih,ih];rfl
    rw [frame,light_cone (y:=fun _ => false) (fun i m n => a i (by omega) (by omega)),
      b,a _ (by omega) (by omega)]
  refine ⟨r+↑k,by omega,by omega,z,?_⟩
  intro i m n
  have f : w (i-r).toNat=false := v _ (by change (i-r).toNat<k;omega)
  rw [show w (i-r).toNat=x i by unfold w;congr 1;omega] at f
  exact f

theorem twice (h : Rightmost (frame x p) x r) (i : Int) (l : r≤i) :
    frame x (p+p) i=x i := by
  have v : Returns x (r+1) p := fun j l => h.2 _ (by omega)
  exact v.twice _ (by omega)

theorem gap (h : Rightmost (frame x p) x r) (z : ∀i<r,x i=false) :
    let g := floorGap x r p
    0<g ∧ g≤4*p ∧ Rightmost (frame x (p+p)) x (r-↑g) := by
  have q : 0<p := by
    by_cases e : p=0
    · rw [e,Ruler.origin] at h
      exact False.elim (h.1 rfl)
    omega
  obtain ⟨j,l,u,w,v⟩ := leading h
  let d := (r+4*↑p-j).toNat
  have b : d≤4*p := by unfold d;omega
  have t : r-↑d+2*↑(p+p:Nat)=j := by unfold d;omega
  have a (i : Int) (s : i<j) : x i=false := by
    by_cases e : i<r
    · exact z _ e
    exact v i (by omega) s
  have e : frame x (p+p) (r-↑d)=true := by
    rw [frame,HeadBoundary.clear (by omega) (fun i _ y => a i (by omega)),
      t,w,z _ (by omega)];rfl
  let g := floorGap x r p
  obtain ⟨f,k,m⟩ := Odometer.first_spec (changes x r (p+p)) (4*p)
  have t₁ : g≤4*p := f
  have t₂ (i : Nat) (s : i<g) : frame x (p+p) (r-↑i)=x (r-↑i) := by
    have e : changes x r (p+p) i=false := k i s
    rw [changes] at e
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ e
  have diff : frame x (p+p) (r-↑g)≠x (r-↑g) := by
    intro y
    have r₀ : g=4*p := m (by change changes x r (p+p) g=false;rw [changes,y,Bool.xor_self])
    have h₁ : frame x (p+p) (r-↑d)=x (r-↑d) := by
      by_cases w : d=g
      · rw [w];exact y
      exact t₂ d (by omega)
    rw [e,z _ (by omega)] at h₁
    contradiction
  have lt : 0<g := by
    by_cases r₀ : g=0
    · exact False.elim (diff (twice h _ (by omega)))
    omega
  refine ⟨lt,t₁,diff,?_⟩
  intro i s
  by_cases u : r≤i
  · exact twice h _ u
  have y := t₂ (r-i).toNat (by change r-↑g<i at s;omega)
  rwa [show r-↑(r-i).toNat=i by omega] at y

end Rule30.Copper.Dart
