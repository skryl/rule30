import Rule30.TwoReachSparseCut

/-!
Even an unrelated encoding of the very same rows would suffice to
decide halting. Only its left seam and the fact of periodicity are
needed. The test is specific to this sparse compilation.
-/
namespace Rule30.Two.Reach.Fast.Sparse
open Ray (Table State)
open Feedback.Five.Latch Feedback.Five.Latch.Once
open First.Resident (Exterior)
open Recurrent
variable {m : Nat} (p : Table m) (s : State m)

theorem after_cut (k t : Nat) (l : tick s k≤t) : ¬Once.pulse (seed p s k) t := by
  let x := seed p s k
  let d := guide p s k
  let u := t-tick s k
  have a : Feedback.Five.Held (frame x (turns s k)) Feedback.Five.Dwell.profile (d.action 4) := by
    rw [← duration p s]
    exact d.run (start p s k)
  have h : (rest (u+1)).Live (frame x (turns s k)) Feedback.Five.Dwell.profile (d.action 4) := by
    refine ⟨?_,a.data⟩
    rw [rest_codes]
    exact a.base.trans (Feedback.Five.Dwell.rotations _).symm
  intro g
  apply quiet h
  refine ⟨u,?_,?_⟩
  · rw [Feedback.Five.Device.cost,rest_codes,List.length_replicate];omega
  apply (Marker.Kind.first.advance _ _ _).mp
  rw [show 13*turns s k+u=t by unfold u tick at *;omega]
  exact g

def check (r : Nat) := decide ((guide p s (bound s r)).action 4=0)

theorem check_iff {r : Nat} (e : Exterior (initial p s) r) :
    check p s r=true ↔ Halts (step p) (stopped p) s := by
  obtain ⟨_,u⟩ := live p s (bound s r)
  have a := (tracks p s _).detects (by unfold valid;decide : valid 4) u
  rw [duration,and_iff_right (by decide : (4:Feedback.Five.State)≠0)] at a
  rw [check,decide_eq_true_eq,← a,halts]
  constructor
  · exact fun ⟨t,_,g⟩ => ⟨t,g⟩
  rintro ⟨t,g⟩
  obtain ⟨k,l,q⟩ := fixed_cut s p e
  refine ⟨t,?_,g⟩
  have z := mono s l
  rw [q] at g
  have v : ¬ tick s k≤t := fun le => after_cut p s k t le g
  unfold tick at v
  omega

def radius (e : Encoding) (w : List Bool) := 873+(-(e.start w)).toNat

theorem exterior {e : Encoding} {w : List Bool} (h : e.row w=initial p s) :
    Exterior (initial p s) (radius e w) := by
  obtain ⟨r,v⟩ := support s
  intro i hi
  unfold radius at hi
  let n := e.left.bits.length*(r+1)
  let j : Int := i-12238*(n:Int)
  have b : r+1≤n := Nat.le_mul_of_pos_left _ e.left.positive
  have far : j< -(r:Int) := by unfold j;omega
  have phase : e.row w i=e.row w j := by
    rw [Encoding.row,Encoding.row,if_pos (by omega),if_pos (by unfold j;omega)]
    have q : (e.start w-j-1).toNat=(e.start w-i-1).toNat+
        e.left.bits.length*(12238*(r+1)) := by
      rw [Nat.mul_left_comm e.left.bits.length 12238]
      change _=_+12238*n
      unfold j
      omega
    simp only [Period.read,q,Nat.add_mul_mod_self_left]
  rw [← h,phase,h,v p j far]
  rw [Feedback.Five.Dwell.profile,Feedback.Five.Dwell.profile,
    if_pos (by unfold j;omega),if_pos (by omega),ground,ground,
    if_pos (by unfold j;omega),if_pos (by omega)]
  unfold j
  congr 2 <;> omega

theorem encoded_check {e : Encoding} {w : List Bool} (h : e.row w=initial p s) :
    check p s (radius e w)=true ↔ Halts (step p) (stopped p) s :=
  check_iff p s (exterior p s h)

end Rule30.Two.Reach.Fast.Sparse
