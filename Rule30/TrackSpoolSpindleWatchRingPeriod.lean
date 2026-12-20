import Rule30.TrackSpoolSpindleWatchRing
import Rule30.Cascade

/-!
An eventually periodic operation stream has an ultimately periodic
strip encoding. A finite bound follows by packing one register per
position of the initial segment and a single period.
-/
namespace Rule30.TrackSpool.Spindle.StripPlan.Ring
set_option maxHeartbeats 5400000

def base (p : Plan) (u : Nat) := 2^(2*(p u).ticks)
def count (p : Plan) : Nat → Nat
  | 0 => 1
  | n+1 => count p n * base p n
def key (p : Plan) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => reg p i n+base p n*key p i n

def Eventual (p : Plan) (s l : Nat) := 0<l ∧ ∀u,s≤u → p (u+l)=p u

variable {p : Plan} {u v s l n i j : Nat}

theorem keyBound (p : Plan) (i n : Nat) : key p i n<count p n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [key,count,Nat.mul_comm (count p n),Nat.add_comm]
    have z : reg p i n<base p n := bound p i n
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left z _)
      (by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ ih)

theorem same (h : key p i n=key p j n) (e : u<n) : reg p i u=reg p j u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [key,key] at h
    have a : reg p i n<base p n := bound p i n
    have b : reg p j n<base p n := bound p j n
    by_cases f : u=n
    · subst u
      have z := congrArg (fun r => r%base p n) h
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using z
    have w : 0<base p n := Nat.two_pow_pos _
    have z := congrArg (fun r => r/base p n) h
    simp only [Nat.add_mul_div_left _ _ w,Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,Nat.zero_add] at z
    exact ih z (by omega)

theorem Eventual.wave (h : Eventual p s l) (i : Nat) (z : s≤u) :
    reg p i (u+l)=reg p i u := by
  induction i generalizing u with
  | zero => rw [reg,reg,h.2 _ z]
  | succ i ih =>
    rw [reg,reg,h.2 _ z,show u+l+1=u+1+l by omega,h.2 _ (by omega),
      ih z,ih (u:=u+1) (by omega)]

theorem Eventual.close (h : Eventual p s l) (q : key p i (s+l)=key p j (s+l))
    (u : Nat) : reg p i u=reg p j u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases e : u<s+l
    · exact same q e
    have f := h.1
    have z := ih (u-l) (by omega)
    have a := h.wave (u:=u-l) i (by omega)
    have b := h.wave (u:=u-l) j (by omega)
    rw [Nat.sub_add_cancel (by omega)] at a b
    rw [a,b,z]

theorem periodic (h : Eventual p s l) :
    ∃m d,0<d ∧ m+d≤count p (s+l) ∧
      ∀u i,field p u (m+i+d)=field p u (m+i) := by
  obtain ⟨a,b,f,q,e⟩ := Cascade.duplicate _ (fun r => key p r (s+l))
    (fun r => keyBound _ r _)
  have z (k u : Nat) : reg p (a+k) u=reg p (b+k) u := by
    induction k generalizing u with
    | zero => exact h.close e u
    | succ k ih => rw [←Nat.add_assoc,←Nat.add_assoc,reg,reg,ih u,ih (u+1)]
  refine ⟨a,b-a,by omega,by omega,?_⟩
  intro u i
  rw [field,field,show a+i+(b-a)=b+i by omega,z]

end Rule30.TrackSpool.Spindle.StripPlan.Ring
