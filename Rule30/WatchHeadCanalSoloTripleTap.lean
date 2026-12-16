import Rule30.WatchHeadCanalSoloTripleRay

/-! Every sufficiently deep physical clock tap supplies all four
pairs. No particular adjacent pair is a unique halt signature there. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)

theorem samples (f : Nat → Bool) (m : Nat) (h : ∀i,f (i+2*m)=(!f i)) (a b : Bool) :
    ∃i<4*m,f i=a ∧ f (i+1)=b := by
  apply Classical.byContradiction
  intro q
  have absent (i : Nat) (l : i<2*m) :
      ¬(f i=a ∧ f (i+1)=b) ∧ ¬((!f i)=a ∧ (!f (i+1))=b) := by
    refine ⟨fun e => q ⟨i,by omega,e⟩,fun e => q ⟨i+2*m,by omega,?_⟩⟩
    rw [show i+2*m+1=i+1+2*m by omega,h,h]
    exact e
  have recurrence : ∀i≤m,f (2*i)=f 0 := by
    intro i v
    induction i with
    | zero => rfl
    | succ i ih =>
      have p := absent (2*i) (by omega)
      have r := absent (2*i+1) (by omega)
      rw [←ih (by omega),show 2*(i+1)=2*i+1+1 by omega]
      have eq : ∀a b x y z:Bool, (¬(x=a∧y=b) ∧ ¬((!x)=a∧(!y)=b)) →
          (¬(y=a∧z=b) ∧ ¬((!y)=a∧(!z)=b)) → z=x := by decide +kernel
      exact eq _ _ _ _ _ p r
  have t := h 0
  rw [Nat.zero_add,recurrence m (by omega)] at t
  cases u : f 0 <;> simp [u] at t

def ray (q : Clock) (k t : Nat) := Ruler.frame q.x t (q.tap k)

theorem flip (q : Clock) (k t : Nat) :
    ray q k (t+q.P*2^k)=(!ray q k t) := by
  rw [ray,ray,Nat.add_comm,Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front (q.change k) t).1

theorem spaced (q : Clock) (k L gap m : Nat) (e : gap*(2*m)=q.P*2^k) (a b : Bool) :
    ∃i<4*m,ray q k (L+gap*i)=a ∧ ray q k (L+gap*i+gap)=b := by
  let f (i : Nat) := ray q k (L+gap*i)
  have h (i : Nat) : f (i+2*m)=(!f i) := by
    unfold f
    rw [Nat.mul_add,e,←Nat.add_assoc,flip]
  obtain ⟨i,l,x,y⟩ := samples f m h a b
  exact ⟨i,l,x,by unfold f at y;rw [Nat.mul_succ,←Nat.add_assoc] at y;exact y⟩

theorem adjacent (q : Clock) (k L : Nat) (a b : Bool) :
    ∃t,L≤t ∧ t<L+2*(q.P*2^(k+1)) ∧ ray q (k+1) t=a ∧ ray q (k+1) (t+1)=b := by
  obtain ⟨i,l,x,y⟩ := spaced q (k+1) L 1 (q.P*2^k) (by
    rw [Nat.one_mul,Nat.pow_succ,←Nat.mul_assoc q.P (2^k) 2];omega) a b
  rw [Nat.pow_succ,←Nat.mul_assoc q.P (2^k) 2]
  exact ⟨L+1*i,by omega,by omega,x,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
