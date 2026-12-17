import Rule30.TrackForkRead

/-! Comparison of the physical order with the odd positions selected
by the first true substitution. -/
namespace Rule30.TrackFork
open TrackBrake
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

theorem sparse (f : Nat → Word) (w : Word) (k : Nat)
    (e : ∀i,i<w.length → depth k i<k → f i=[]) :
    fuse f w.length=fuse (fun j => f (2^k*j)) (thin w k).length := by
  induction k generalizing f w with
  | zero => simp [thin]
  | succ k ih =>
    have g (i : Nat) (l : 2*i+1<w.length) : f (2*i+1)=[] := by
      apply e _ l
      rw [depth,if_neg (by omega)]
      omega
    rw [peel f _ g,←Track.thin_length,thin,Nat.pow_succ']
    have h (i : Nat) (l : i<(Track.thin w).length) (a : depth k i<k) :
        f (2*i)=[] := by
      rw [Track.thin_length] at l
      apply e _ (by omega)
      rw [depth,if_pos (by omega),show 2*i/2=i by omega]
      omega
    simpa only [Nat.mul_assoc] using ih (fun i => f (2*i)) (Track.thin w) h

theorem dropped (f : Nat → Word) (n : Nat) (h : 0<n → f 0=[]) :
    fuse f n=fuse (fun j => f (j+1)) (n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => simp [fuse,h (by decide)]
    | succ n ih => rw [fuse,ih (fun _ => h (by omega))];rfl

theorem alternate (f : Nat → Word) (g : Bool → Word) (v : Word)
    (h : ∀j a,v[j]?=some a → f j=if j%2=1 then g a else []) :
    fuse f v.length=(Track.thin v.tail).flatMap g := by
  have z (j : Nat) (l : j<v.length) (e : j%2=0) : f j=[] := by
    rw [h j _ (List.getElem?_eq_getElem l),if_neg (by omega)]
  rw [dropped f _ (fun l => z _ l rfl),←List.length_tail,peel,←Track.thin_length]
  · apply direct
    intro i a l
    rw [Track.thin_tail] at l
    rw [h _ _ l,if_pos (by omega)]
  intro i l
  rw [List.length_tail] at l
  exact z _ (by omega) (by omega)

theorem selected (d j : Nat) :
    d<depth (d+1) (2^(d+1)*j) ∧ gate d (2^(d+1)*j)=decide (j%2=1) := by
  refine ⟨(layer _ _ _ (Nat.le_refl _)).mpr ⟨j,rfl⟩,?_⟩
  rw [gate,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem joined (p : Bool) (u : Word) :
    u.flatMap (out p)=Weave.input (u.flatMap (expansion p)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [out,Weave.input,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]

theorem fourth (p : Bool) (d : Nat) (w : Word) :
    scan (board p d w) d w.length (stop d+40)=
      Weave.input ((Track.thin (thin w (d+1)).tail).flatMap (expansion p)) := by
  let f := piece (board p d w) d (stop d+40)
  have z (i : Nat) (l : i<w.length) (h : depth (d+1) i<d+1) : f i=[] := by
    rw [show f i=_ from readback (p:=p) (d:=d) (List.getElem?_eq_getElem l),
      if_neg (by intro g;omega)]
  rw [scan,sparse f w (d+1) z,←joined]
  apply alternate
  intro j a e
  rw [thin_at] at e
  rw [show f _=_ from readback (p:=p) (d:=d) e]
  simp only [(selected d j).1,(selected d j).2,true_and,decide_eq_true_eq]

end Rule30.TrackFork
