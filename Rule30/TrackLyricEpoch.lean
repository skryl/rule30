import Rule30.TrackLyricThree
import Rule30.Ruler

/-! A path advances by one site per tick and moves to a different ray
at powers of two. If the backward offset grows more slowly than three
rays per two doublings, each sufficiently late epoch sees all possible
phases of its observation wedge. Changing the age of the initial row
cannot change which clips occur during that epoch. -/
namespace Rule30.TrackLyric.Epoch
open Ruler (frame)
open Three (Repeats)
set_option Elab.async false
set_option maxHeartbeats 800000

def path (f : Nat → Int) (t : Nat) : Int := t-f t.log2
def scene (f : Nat → Int) (w : Nat) (x : Row) (t d j : Nat) :=
  run x (t+d) (path f t-w+d+j)

def slow (f : Nat → Int) := ∀k : Int,∃N : Nat,∀n : Nat,N≤n → f n+k<↑(3*((n-1)/2):Nat)

theorem ordinary : slow (fun n => n) := by
  intro k
  exact ⟨2*k.toNat+10,fun n l => by dsimp only;omega⟩

theorem scaled (a q : Nat) (l : 2*a<3*q) (b : Int) :
    slow (fun n => ↑(a*n/q:Nat)+b) := by
  intro k
  have h : 0<q := by omega
  refine ⟨2*q*((b+k).toNat+5),fun n d => ?_⟩
  have g := Nat.mul_le_mul_right n l
  have y : q*(a*n/q)≤a*n := Nat.mul_div_le _ _
  have c : n≤2*((n-1)/2)+2 := by omega
  have r := Nat.mul_le_mul_left (3*q) c
  have e : a*n/q+(b+k).toNat<3*((n-1)/2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*q)
    have e : (3*q)*(2*((n-1)/2)+2)=2*q*(3*((n-1)/2))+6*q := by
      rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
      rw [show 3*q*2=2*q*3 by omega]
      omega
    rw [e,Nat.mul_assoc 3 q n] at r
    rw [Nat.mul_add,show (2*q)*(a*n/q)=2*(q*(a*n/q)) by rw [Nat.mul_assoc]]
    rw [Nat.mul_add,show 2*q*5=10*q by omega] at d
    rw [Nat.succ_mul,Nat.mul_assoc 2 a n,Nat.mul_assoc 3 q n] at g
    omega
  dsimp only
  omega

variable {x : Row} {b : Int} {n p : Nat}

theorem period (a : Repeats x b n p) (t i : Nat) {z : Int} (l : b-z<n) :
    frame x (t+p*i) z=frame x t z := by
  have h (s : Nat) : frame x (s+p) z=frame x s z := by
    have v := a s (b-z) l
    unfold Cascade.frame at v
    rw [show b+↑(s+p:Nat)-(b-z)=z+↑(s+p:Nat) by omega,
      show b+↑s-(b-z)=z+↑s by omega] at v
    exact v
  induction i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]

theorem copies (a : Repeats x b n p) {t u : Nat} (g : Nat → Int) (w r s : Nat)
    (same : g t.log2=g u.log2) (deep : b+g t.log2+w<n)
    (eq : ∃i j,r+t+p*i=s+u+p*j) :
    scene g w (frame x r) t=scene g w (frame x s) u := by
  obtain ⟨i,j,h⟩ := eq
  funext d k
  let z := -g t.log2-w+k
  have l : b-z<n := by unfold z;omega
  have e : frame x (r+(t+d)) z=frame x (s+(u+d)) z := by
    rw [←period a _ i l,←period a (s+(u+d)) j l,
      show r+(t+d)+p*i=s+(u+d)+p*j by omega]
  rw [Ruler.add x r,Ruler.add x s] at e
  unfold frame at e
  rw [scene,scene,show path g t-w+d+k=z+↑(t+d:Nat) by unfold path z;omega,
    show path g u-w+d+k=z+↑(u+d:Nat) by unfold path z;omega]
  exact e

theorem matchTime (p a b : Nat) (h : 0<p) :
    ∃d,d<p ∧ ∃i j,a+p*i=b+d+p*j := by
  let v := a+p*b-b
  have l : b≤p*b := by simpa using Nat.mul_le_mul_right b h
  refine ⟨v%p,Nat.mod_lt _ h,b,v/p,?_⟩
  have e := Nat.mod_add_div v p
  unfold v at *
  omega

theorem slide (h : ∀j,b<j → x j=false) (g : Nat → Int) (w r s t : Nat)
    (n : Nat) (ne : t.log2=n) (pos : 1≤n) (deep : b+g n+w<↑(3*((n-1)/2):Nat)) :
    ∃u,u.log2=n ∧ scene g w (frame x r) t=scene g w (frame x s) u := by
  let p := 2^(2*((n-1)/2)+1)
  have bound : p≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨d,l,i,j,y⟩ := matchTime p (r+t) (s+2^n) (Nat.two_pow_pos _)
  have e : (2^n+d).log2=n := by
    have a := Nat.two_pow_pos n
    have lower := (Nat.le_log2 (show 2^n+d≠0 by omega)).mpr (Nat.le_add_right (2^n) d)
    have upper : (2^n+d).log2<n+1 :=
      (Nat.log2_lt (by omega)).mpr (by rw [Nat.pow_succ];omega)
    omega
  exact ⟨_,e,copies (Three.blank h ((n-1)/2)) g w r s (by rw [ne,e])
    (by rw [ne];exact deep) ⟨i,j,by rw [←Nat.add_assoc s];exact y⟩⟩

end Rule30.TrackLyric.Epoch
