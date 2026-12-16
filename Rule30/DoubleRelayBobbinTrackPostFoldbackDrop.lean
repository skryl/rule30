import Rule30.DoubleRelayBobbinTrackPostFoldbackSingle

/-! If the intermediate row has no eventual period p and the first
row has no eventual period 2p, then reverse evaluation gives an
unbounded descent of the pair potential on every live periodic tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

def compareAt (x : Row) (p : Nat) (j : Int) :=
  shape (cell x j) (cell x (j-↑p))

def energy (x : Row) (p : Nat) (j : Int) :=
  level (cell (Rule30.step x) (j+1)) (cell (Rule30.step x) (j+1-↑p))
    (compareAt x (2*p) j) (compareAt x (2*p) (j-↑p))

variable {x : Row} {a c p : Nat} {j : Int}

theorem varies (h : Exterior (Rule30.step x) a p) (n : ¬Tail x p)
    (l : j< -↑a) : compareAt x p j≠3 := by
  apply distinct (b:=Rule30.step x j)
  intro e
  have d := distinctCells h n (j:=j-1) (by omega)
  rw [show j-1-↑p=j-↑p-1 by omega,earlier,earlier,whole h _ l,e] at d
  exact d rfl

theorem changed (h : Exterior (Rule30.step x) a p) (l : j< -↑a) :
    compareAt x p (j-1)=change (Rule30.step x j) (compareAt x p j) := by
  rw [compareAt,show j-1-↑p=j-↑p-1 by omega,earlier,earlier,whole h _ l,change_shape]
  rfl

theorem dissipate (h : Exterior (Rule30.step (Rule30.step x)) a p)
    (f : Exterior (Rule30.step x) c (2*p))
    (e : ¬Tail (Rule30.step x) p) (d : ¬Tail x (2*p))
    (l : j+1< -↑a) (r : j< -↑c) :
    energy x p (j-1)+(Rule30.step (Rule30.step x) (j+1)).toNat≤energy x p j := by
  let z := Rule30.step x
  let b := Rule30.step z (j+1)
  have h0 := varies h e l
  unfold compareAt at h0
  have q := decrease b _ _ (compareAt x (2*p) j) (compareAt x (2*p) (j-↑p))
    h0 (varies f d r) (varies f d (j:=j-↑p) (by omega))
  have left : cell z (j-1+1)=prev b (cell z (j+1)) := by
    rw [show j-1+1=j+1-1 by omega,earlier]
  have right : cell z (j-1+1-↑p)=prev b (cell z (j+1-↑p)) := by
    rw [show j-1+1-↑p=j+1-↑p-1 by omega,earlier,whole h _ l]
  have u : (prev b (cell z (j+1))).1=z j := by
    rw [←left,show j-1+1=j by omega]
    rfl
  have v : (prev b (cell z (j+1-↑p))).1=z (j-↑p) := by
    rw [←right,show j-1+1=j by omega]
    rfl
  rw [u,v] at q
  rw [energy,left,right,changed f r,show j-1-↑p=j-↑p-1 by omega,changed f (by omega)]
  exact q

theorem descent (y : Row) (g : Live y) (f : Int → Nat) (r : Int)
    (s : ∀j≤r,f (j-1)+(y (j+1)).toNat≤f j) : False := by
  have mono (i j : Int) (u : i≤j) (v : j≤r) : f i≤f j := by
    have q (k : Nat) : f (j-↑k)≤f j := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := s (j-↑k) (by omega)
        rw [show j-↑(k+1:Nat)=j-↑k-1 by omega]
        omega
    simpa only [show j-↑(j-i).toNat=i by omega] using q (j-i).toNat
  have lower (n : Nat) (j : Int) (l : j≤r) : n≤f j := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      obtain ⟨i,u,v⟩ := g true j
      have a := s (i-1) (by omega)
      have b := mono (i-1) j (by omega) l
      have c := ih (i-1-1) (by omega)
      rw [show i-1+1=i by omega,v,Bool.toNat_true] at a
      omega
  have := lower (f r+1) r (by omega)
  omega

theorem doubleLive (h : Exterior (Rule30.step (Rule30.step x)) a p)
    (l : 0<p) (g : Live (Rule30.step (Rule30.step x))) :
    Exterior x (a+9*p+4) (2*p) := by
  have f := single h l g
  have w := single f (by omega) (previousLive g)
  rw [show a+3*p+2+3*(2*p)+2=a+9*p+4 by omega] at w
  apply trim w (by omega)
  by_cases o : Tail (Rule30.step x) p
  · obtain ⟨b,z⟩ := o
    exact ⟨_,single z l (previousLive g)⟩
  apply Classical.byContradiction
  intro d
  apply descent _ g (energy x p) (-↑(a+9*p+4:Nat))
  intro j r
  exact dissipate h f o d (by omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
