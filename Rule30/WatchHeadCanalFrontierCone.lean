import Rule30.WatchHeadCanalFrontierFast
import Rule30.WatchHeadCanalCode
import Rule30.WatchHeadCanalSpeedLength

/-! Outside a cone of slope 41/129 in the western medium the
background words continue to follow the original thirteen phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Ruler (frame)
open Fast (Clock)
open East (position)
open Compass.Pulse (Word)

variable {t n : Nat} {b i : Int} {x : Row} {c : Clock}
  {e : Encoding} {w : Word}

theorem aligned (h : Lower x b t) (n : Nat) :
    Lower x (b-41*↑n) (t+n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show b-41*↑(n+1:Nat)=b-41*↑n-41 by omega,Nat.add_succ]
    exact ih.west

theorem cold (h : Lower x b 0) {k : Nat} (l : k+2≤129*(n+1)) :
    Lower (run x k) (b-41*↑(n+1:Nat)) (n+1+k) := by
  induction k with
  | zero => simpa only [Nat.zero_add,Nat.add_zero] using aligned h (n+1)
  | succ k ih => exact (ih (by omega)).next (standard h n _ (by omega))

theorem repeats (h : Lower x b t) (l : i≤b) : x (i-533)=x i := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=b-↑k := ⟨(b-i).toNat,by omega⟩
  rw [show b-↑k-533=b-↑(k+533:Nat) by omega,h,h,ground,ground,field,field,periodic]

theorem front (h : Lower x b 0) (q : Rightmost (frame x t) x i) :
    129*(b+1) ≤ 129*(i+575)+170*↑t := by
  let n := (t+1)/129
  have k : t+2≤129*(n+1) := by unfold n; omega
  apply Int.le_of_not_gt
  intro r
  have y := q.2 (i+533) (by omega)
  rw [frame,←repeats (cold h k) (i:=i+533+↑t) (by unfold n;omega),
    ←repeats h (i:=i+533) (by omega),
    show i+533+↑t-533=i+↑t by omega,Int.add_sub_cancel] at y
  exact q.1 y

theorem region (h : e.left=wall) (w : Word) :
    Lower (e.row w) (e.start w-1) 0 := by
  intro i
  rw [Encoding.row,if_pos (by omega),h,wall_read,
    show (e.start w-(e.start w-1-↑i)-1).toNat=i by omega]

theorem motion (h : e.left=wall) (q : c.x=e.row w) (j u : Nat) :
    129*(e.start w+↑(c.P*u:Nat)) ≤
      129*(position c j u+575)+340*↑(c.P*2^j:Nat) := by
  have g := c.change (j+1)
  change Rightmost (frame c.x (c.P*2^(j+1))) c.x _ at g
  rw [q] at g
  have v := front (region h w) g
  rw [Nat.pow_succ,←Nat.mul_assoc] at v
  unfold position
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
