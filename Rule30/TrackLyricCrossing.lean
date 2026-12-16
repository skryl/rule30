import Rule30.TrackLyricPath

/-! If a finite observation follows the changing path itself, a
clip can straddle a power of two. The old and new rays then replay
a bounded number of steps near the installation. At large enough
depth all such clips are blank. -/
namespace Rule30.TrackLyric.Epoch
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1100

def growing (g : Nat → Int) := ∀b : Int,∃n : Nat,∀i,n≤i → b≤g i

theorem logGrows : growing (fun n => n) :=
  fun b => ⟨b.toNat,fun i l => by dsimp only;omega⟩

theorem scaledGrows (a q : Nat) (pos : 0<a) (l : 0<q) (b : Int) :
    growing (fun n => ↑(a*n/q:Nat)+b) := by
  intro i
  refine ⟨(i-b).toNat*q,fun n h => ?_⟩
  have m : n≤a*n := by simpa using Nat.mul_le_mul_right n pos
  have r : (i-b).toNat≤a*n/q := (Nat.le_div_iff_mul_le l).mpr (by omega)
  dsimp only
  omega

abbrev Clip (w h : Nat) := Fin h → Fin (2*w+1) → Bool
def trail (g : Nat → Int) (w h : Nat) (x : Row) (t : Nat) : Clip w h :=
  fun d j => run x (t+d) (path g (t+d)-w+j.val)

variable {g : Nat → Int} {p : CTS.Program} {w h n t : Nat}

theorem inEpoch (l : 2^n≤t) (e : t<2^(n+1)) : t.log2=n := by
  have b := Nat.two_pow_pos n
  have a := (Nat.le_log2 (show t≠0 by omega)).mpr l
  have c := (Nat.log2_lt (show t≠0 by omega)).mpr e
  omega

theorem inside (l : 2^n≤t) (e : t+h<2^(n+1)) (x : Row) (d : Fin h) (j : Fin (2*w+1)) :
    trail g w h x t d j=scene g w x t d j := by
  have b : (t+d.val).log2=n := inEpoch (by omega) (by omega)
  rw [trail,scene,path,path,b,inEpoch l (by omega : t<2^(n+1))]
  congr 1
  omega

/-- Reset near a dyadic boundary, even when the reading is a few
ticks before that boundary. The Queue age absorbs this difference. -/
theorem reset (p : CTS.Program) (u : Word) (n h t : Nat) (j : Int)
    (a : h≤Queue.stamp p u) (l : 2^n≤t+h) (r : t≤2^n+h)
    (deep : Queue.stop p-j<↑(3*((n-1)/2):Nat)) (pos : 1≤n)
    (outside : j< -2*(↑(Queue.stamp p u)+(h:Int))) :
    frame ((Queue.code p).row u) t j=false := by
  let r0 := Queue.stamp p u+t-2^n
  have c : r0≤Queue.stamp p u+h := by unfold r0;omega
  obtain ⟨q,b⟩ := Nat.pow_dvd_pow 2 (show 2*((n-1)/2)+1≤n by omega)
  have v := period (Three.blank (east p) ((n-1)/2)) r0 q deep
  rw [←b,show r0+2^n=Queue.stamp p u+t by unfold r0;omega] at v
  rw [Queue.encoded,Queue.prepared,←Ruler.add,v,frame]
  apply ((Queue.panel p).e.start.after _).2
  change _<(0:Int)-_
  omega

theorem cross (a : slow g) (b : growing g) (p : CTS.Program) (u : Word)
    (w h : Nat) (age : h≤Queue.stamp p u) :
    ∃N : Nat,∀n t : Nat,N≤n → 2^n≤t → t<2^(n+1) → 2^(n+1)≤t+h →
      trail g w h ((Queue.code p).row u) t=fun _ _ => false := by
  obtain ⟨r,hr⟩ := a (Queue.stop p+w)
  obtain ⟨s,hs⟩ := b (2*(↑(Queue.stamp p u)+(h:Int))+w+1)
  refine ⟨r+s+h+2,fun n t z l e c => ?_⟩
  funext d j
  have hi : h<2^n := Nat.lt_trans (by omega) (Nat.lt_two_pow_self (n:=n))
  have low : n≤(t+d.val).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have top : (t+d.val).log2<n+2 := (Nat.log2_lt (by omega)).mpr (by
    rw [show n+2=n+1+1 by omega,Nat.pow_succ]
    rw [Nat.pow_succ] at e ⊢
    omega)
  have o := hr (t+d.val).log2 (by omega)
  have y := hs (t+d.val).log2 (by omega)
  let k := -g (t+d.val).log2-w+j.val
  have zero := reset p u (n+1) h (t+d.val) k age (by omega) (by omega)
    (by unfold k;omega) (by omega) (by unfold k;omega)
  rw [trail,path,show (↑(t+d.val:Nat):Int)-g (t+d.val).log2-w+j.val=k+↑(t+d.val:Nat)
    by unfold k;omega]
  exact zero

end Rule30.TrackLyric.Epoch
