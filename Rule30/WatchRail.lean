import Rule30.WatchGuard
import Rule30.WatchRelayCell

/-!
A controller can put a fresh finite word to the left of an existing
register, then consume any fixed silent pulse sequence. The whole
remaining rail and right word are accounted for at the next visit.
-/
namespace Rule30.Watched.Control.FeedRail

open Store

def rewind : List Bool → Rail → Rail
  | [],p => p
  | c::cs,p => shove (rewind cs p) c

def insert (n a : Nat) (p : Rail) : Rail :=
  fun j => if j<n then a.testBit (n-1-j) else p (j-n)

def shift (k : Nat) (x : Row) : Row := fun i => x (i-↑k)

theorem shift_zero (x : Row) : shift 0 x=x := by funext i;simp [shift]

theorem shifts (j k : Nat) (x : Row) : shift (j+k) x=shift k (shift j x) := by
  funext i
  rw [shift,shift,shift,show i-↑(j+k:Nat)=i-↑k-↑j by omega]

theorem moved (k : Nat) (x : Row) (t : Nat) : run (shift k x) t=shift k (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    rw [step,shift,shift,shift,shift,step,show i-1-↑k=i-↑k-1 by omega,
      show i+1-↑k=i-↑k+1 by omega]

theorem place {x z n a : Nat} (p : Rail) (m : Match z a n) (h : z >>> n=x) :
    shift n (build (insert n a p) x)=build p z := by
  funext i
  rw [shift]
  by_cases l : i≤0
  · rw [build,if_pos (by omega),insert,if_neg (by omega),build,if_pos l,
      show (-(i-↑n)).toNat-n=(-i).toNat by omega]
  by_cases k : i≤↑n
  · rw [build,if_pos (by omega),insert,if_pos (by omega),build,if_neg l,
      show n-1-(-(i-↑n)).toNat=(i-1).toNat by omega,m _ (by omega)]
  rw [build,if_neg (by omega),build,if_neg l,←h,Nat.testBit_shiftRight,
    show n+(i-↑n-1).toNat=(i-1).toNat by omega]

theorem journey {bits : List Bool} {x : Nat} (h : Twelve.allowed bits x=true) (y : Rail) :
    Gap (build (rewind bits y) x) bits.length (build y (feed bits x)) := by
  induction bits generalizing x with
  | nil => exact Gap.refl _
  | cons c cs ih =>
    rw [Twelve.allowed,Bool.and_eq_true] at h
    have e : c=false → x.testBit 0=false := by
      intro a
      simpa only [a,Bool.false_or,Bool.not_eq_true'] using h.1
    rw [rewind,List.length_cons,Nat.add_comm,feed]
    exact (Gap.single _ _ _ e).trans (ih h.2)

theorem chain (u v : List Bool) (p : Rail) : rewind (u++v) p=rewind u (rewind v p) := by
  induction u with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,rewind,ih,rewind]

def Ground (p : Rail) (a : Nat) := ∀ i,p (i+a)=ground 0 i

variable {p : Rail} {a : Nat}

theorem Ground.prepend (h : Ground p a) (n z : Nat) : Ground (insert n z p) (n+a) := by
  intro i
  rw [insert,if_neg (by omega),show i+(n+a)-n=i+a by omega,h]

theorem Ground.pulses (h : Ground p a) (cs : List Bool) (e : cs.length%2=0) :
    Ground (rewind cs p) (span cs+a) := by
  match cs with
  | [] => rw [show span []=0 from rfl,Nat.zero_add];exact h
  | [_] => simp at e
  | c::d::cs =>
    have v := Ground.pulses h cs (by simp at e;omega)
    intro i
    rw [rewind,rewind,show i+(span (c::d::cs)+a)=i+31+(span cs+a) by simp [span];omega]
    exact two v _ _ _
termination_by cs.length

end Rule30.Watched.Control.FeedRail
