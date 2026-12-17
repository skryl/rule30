import Rule30.TrackPairReadSinglePath

/-! No moving ray admits 00100. A pair of isolated ones with
at least two adjacent zeros outside each end therefore requires
two distinct clusters of physical pauses. -/
namespace Rule30.TrackPairRead.Single
open TrackFlag.Walk (date valid epoch)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 4200000

def mark (f : Nat → Bool) (u : Nat) :=
  2≤u ∧ f (u-2)=false ∧ f (u-1)=false ∧ f u=true ∧ f (u+1)=false ∧ f (u+2)=false

def report (f : Nat → Bool) (v : Nat) :=
  mark f v ∧ ∃u,mark f u ∧ u+32≤v ∧ (v-u)%2=1 ∧ ∀t,u<t → t<v → f t=false

theorem forbidden (a b c d e f g h i : Bool) :
    let l := localRule
    let m := l a b c
    let n := l b c d
    let o := l c d e
    let p := l d e f
    let q := l e f g
    let r := l f g h
    let s := l g h i
    let t := l m n o
    let u := l n o p
    let v := l o p q
    let w := l p q r
    let z := l q r s
    let x := l t u v
    a=false → m=false → t=true → x=false → l x (l u v w) (l v w z)≠false := by
  decide +revert +kernel

theorem steady (x : Row) (t : Nat) (r : Int) :
    frame x t r=false → frame x (t+1) r=false → frame x (t+2) r=true →
    frame x (t+3) r=false → frame x (t+4) r≠false := by
  have b (j : Nat) (i : Int) : frame x (j+1) i =
      localRule (frame x j i) (frame x j (i+1)) (frame x j (i+2)) :=
    TrackFlag.Walk.update x j i
  have v (j k : Nat) : frame x (t+(j+1)) (r+↑k) =
      localRule (frame x (t+j) (r+↑k)) (frame x (t+j) (r+↑(k+1:Nat)))
        (frame x (t+j) (r+↑(k+2:Nat))) := by
    rw [←Nat.add_assoc,b,show r+↑k+1=r+↑(k+1:Nat) by omega,
      show r+↑k+2=r+↑(k+2:Nat) by omega]
  have z : ∀j : Nat,frame x (t+j) r=frame x (t+j) (r+↑(0:Nat)) := by simp
  rw [show frame x t r=frame x (t+0) (r+↑(0:Nat)) by simp,z 1,z 2,z 3,z 4,
    v 3 0,v 2 0,v 2 1,v 2 2,v 1 0,v 1 1,v 1 2,v 1 3,v 1 4,
    v 0 0,v 0 1,v 0 2,v 0 3,v 0 4,v 0 5,v 0 6]
  exact forbidden _ _ _ _ _ _ _ _ _

variable {p : CTS.Program} {u : Nat} {x : Row}

theorem atRay {r : Int} {t : Nat} (h : path p t=r+↑t) (x : Row) :
    view p x t=frame x t r := by rw [view,h];rfl

theorem license (h : mark (view p x) u) :
    ∃t,u-1≤t ∧ t≤u+2 ∧ holds p t := by
  obtain ⟨l,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro z
  let r := path p (u-2)-↑(u-2:Nat)
  have m (i : Nat) (j : u-2≤i) (k : i≤u+2) : path p i=r+↑i := by
    induction j with
    | refl => unfold r;omega
    | @step i y ih =>
      have g : u-2≤i := y
      have f : ¬holds p (i+1) := fun s => z ⟨_,by omega,by omega,s⟩
      rw [holds,Nat.add_sub_cancel] at f
      have := speed p i
      have := ih (by omega)
      change path p (i+1)=r+↑(i+1:Nat)
      omega
  have v (i : Nat) (q : i≤4) : view p x (u-2+i)=frame x (u-2+i) r :=
    atRay (m _ (by omega) (by omega)) _
  apply steady x (u-2) r
  · exact (v 0 (by decide)).symm.trans a
  · rwa [←v 1 (by decide),show u-2+1=u-1 by omega]
  · rwa [←v 2 (by decide),show u-2+2=u by omega]
  · rwa [←v 3 (by decide),show u-2+3=u+1 by omega]
  rwa [←v 4 (by decide),show u-2+4=u+2 by omega]

theorem near (h : mark (view p x) u) :
    ∃e,(valid p e ∧ date p e-5≤u ∧ u≤date p e-2) ∨
      (finish p e≤u ∧ u≤finish p e+22) := by
  obtain ⟨t,l,b,g⟩ := license h
  have a := h.1
  refine ⟨epoch p t,?_⟩
  have f := room p (epoch p t)
  rcases paused (by omega) g rfl with ⟨k,d⟩|k
  · exact .inl ⟨k,by omega,by omega⟩
  exact .inr (by omega)

end Rule30.TrackPairRead.Single
