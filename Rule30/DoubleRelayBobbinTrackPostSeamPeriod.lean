import Rule30.TrackChimeCourierLine

/-! A complete common period of two western exteriors
determines the entire overlap to its west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {x y : Row} {a p b q : Nat}

theorem whole (h : Exterior x a p) (i : Int) (l : i< -↑a) : x (i-↑p)=x i := by
  have r := h (-1-a-i).toNat
  rwa [show (-1:Int)-↑(a+(-1-a-i).toNat+p:Nat)=i-↑p by omega,
    show (-1:Int)-↑(a+(-1-a-i).toNat:Nat)=i by omega] at r

theorem back (h : ∀i : Int,i< -↑a → x (i-↑p)=x i) : Exterior x a p := by
  intro k
  rw [show (-1:Int)-↑(a+k+p:Nat)= -1-↑(a+k:Nat)-↑p by omega]
  exact h _ (by omega)

theorem forward (h : Exterior x a p) (t : Nat) : Exterior (run x t) (a+t) p := by
  apply back
  intro j f
  have e : run (view x (-↑p)) t j=run x t j := by
    apply light_cone
    intro i _ u
    rw [view,show -↑p+i=i-↑p by omega,whole h _ (by omega)]
  rwa [HiddenTile.Fir.view_run,view,show -↑p+j=j-↑p by omega] at e

theorem rebase (h : Exterior x a p) (d : Nat) : Exterior (view x d) (a+d) p := by
  apply back
  intro i l
  rw [view,view,←Int.add_sub_assoc,whole h _ (by omega)]

theorem scale (h : Exterior x a p) (n : Nat) : Exterior x a (p*n) := by
  apply back
  intro i l
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show i-↑(p*n+p:Nat)=i-↑(p*n:Nat)-↑p by omega,whole h _ (by omega),ih]

theorem extend (h : Exterior x a p) (k : Exterior y b q) (u : 0<p) (v : 0<q)
    (j : Int) (l : j< -↑a) (r : j< -↑b)
    (e : ∀i : Int,j-↑(p*q:Nat)<i → i≤j → x i=y i) : ∀i≤j,x i=y i := by
  have g : Exterior y b (p*q) := by rw [Nat.mul_comm];exact scale k p
  have f := scale h q
  have s := Nat.mul_pos u v
  intro i hi
  let m := (j-i).toNat
  let d := (j-i).toNat%(p*q)
  let z := (j-i).toNat/(p*q)
  have a0 : d+p*q*z=m := Nat.mod_add_div m (p*q)
  have a1 : d<p*q := Nat.mod_lt _ s
  have a2 : i=j-↑d-↑(p*q*z:Nat) := by unfold m at a0;omega
  rw [a2,whole (scale f z) _ (by omega),whole (scale g z) _ (by omega)]
  exact e _ (by omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
