import Rule30.CouplerArchiveWave

/-! A finite observation bound independent of the absolute age
and of the data east of the MARCH receiver. -/
namespace Rule30.Coupler.Archive
open Center.Reverse (word short crop tail)
open Center (word_bit)
open MovingReel.March (station position)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Watched.Control.Motion.Vault.Ray (hop hop_bit nextWidth)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {k m n t u v p : Nat}

theorem inside (e : word x a n=word y b n) (l : 0≤i) (u : i<n) : x (a+i)=y (b+i) := by
  have r := congrArg (fun w : Nat=>w.testBit i.toNat) e
  dsimp only at r
  rw [word_bit _ _ (by omega),word_bit _ _ (by omega),Int.toNat_of_nonneg l] at r
  exact r

theorem restore (f : 0<p)
    (w : ∀r≤a+39*↑p,run x (26*p) (r-13*↑p)=x r)
    (l : 64≤i)
    (e : ∀r,a<r → r≤a+52*↑p → x r=x (r-i)) :
    ∀r≤a,x r=x (r-i) := by
  have d (n : Nat) : ∀r,a-↑n<r → r≤a+52*↑p → x r=x (r-i) := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      intro r g k
      by_cases z : a-↑n<r
      · exact ih _ z k
      rw [show r-i= -i+r by omega]
      change x r=view x (-i) r
      apply force (t:=26*p)
      · rw [view_run,view,show -i+(r+↑(26*p))=r+39*↑p-i-13*↑p by omega,
          show r+↑(26*p)=r+39*↑p-13*↑p by omega,w _ (by omega),
          w _ (by omega),ih (r+39*↑p) (by omega) (by omega)]
      intro j h m
      rw [view,show -i+j=j-i by omega]
      exact ih _ (by omega) (by omega)
  intro r g
  exact d ((a-r).toNat+1) _ (by omega) (by omega)

def budget (p : Nat) := 64*2^(52*p)+39*p+1

theorem distinct (h : Drive.West x Triple.loop)
    (g : Drive.West (station x 1) Triple.loop) (f : 0<p)
    (v : Drive.West (station x p) Triple.loop) (u : budget p≤n) :
    word x 0 n ≠ word (station x p) 0 n := by
  intro e
  let F := fun j : Nat=>word x (64*(j:Int)+1) (52*p)
  obtain ⟨r,s,c,b,q⟩ := Cascade.duplicate (2^(52*p)) F (fun _=>short ..)
  let a : Int := 64*s
  let δ : Int := 64*s-64*r
  have l : 64≤δ := by unfold δ;omega
  have w (j : Int) (m : j≤a+39*↑p) : run x (26*p) (j-13*↑p)=x j := by
    have z : station x p j=x j := by
      by_cases d : j<0
      · rw [h _ d,v _ d]
      unfold a at m
      unfold budget at u
      simpa using (inside (i:=j) e (by omega) (by omega)).symm
    unfold station view position at z
    rw [show j-13*↑p= -13*↑p+j by omega]
    exact z
  apply noShift (i:=δ) h g l
  have k (j : Int) (m : a<j) (d : j≤a+52*↑p) : x j=x (j-δ) := by
    unfold F at q
    have y := inside (i:=j-a-1) q.symm (by omega) (by omega)
    unfold a at y
    unfold δ
    rwa [show 64*(s:Int)+1+(j-64*s-1)=j by omega,
      show 64*(r:Int)+1+(j-64*s-1)=j-(64*s-64*r) by omega] at y
  intro j m
  exact restore f w l k _ (by unfold a;omega)

end Rule30.Coupler.Archive
