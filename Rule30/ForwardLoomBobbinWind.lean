import Rule30.ForwardLoomBobbinSpoolGrowth

/-! Two opposed phase pairs suffice to force growth of *any*
residue word with a productive digit. The choice is made just
once. The growing part consists of descendants of a single digit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wind
open Action (act below)
open Spool (train family safe allowed)

def live (w : Tape) := ∃r∈w,r≠3
def first (b : Bool) : Tape := if b then [3,4] else [4,3]
def route (b : Bool) (n : Nat) := first b ++ train n

def pass (b : Bool) (d r : Digit) : Tape :=
  let p : Digit := if b then 3 else 4
  let q : Digit := if b then 4 else 3
  (send q (send (p+d) [r]).ones).ones

def good : Tape → Bool
  | [] => false
  | r::_ => allowed true r

theorem cases20 (d r : Digit) (h : r≠3) :
    good (pass false d r) || good (pass true d r) := by
  decide +revert +kernel

theorem initial {w : Tape} (h : live w) :
    ∃u r v d,w=u++r::v ∧ r≠3 ∧ ∀p,send p u=⟨p+d,[]⟩ := by
  induction w with
  | nil => simp [live] at h
  | cons r w ih =>
    by_cases f : r=3
    · subst r
      obtain ⟨u,s,v,d,a,e,g⟩ := ih (by simpa [live] using h)
      refine ⟨3::u,s,v,1+d,by rw [a];rfl,e,?_⟩
      intro p
      rw [send.cons]
      change send (p+1) u=_
      rw [g,show p+1+d=p+(1+d) from (by decide : ∀p d : Digit,p+1+d=p+(1+d)) _ _]
    refine ⟨[],r,w,0,rfl,f,?_⟩
    intro p
    rw [send.nil,show p+0=p from (by decide : ∀p : Digit,p+0=p) _]

theorem front {u v : Tape} {d r : Digit}
    (e : ∀p,send p u=⟨p+d,[]⟩) (b : Bool) :
    ∃z,below (u++r::v) (first b)=pass b d r++z := by
  have p (a c : Digit) :
      ∃z,below (u++r::v) [a,c]=(send c (send (a+d) [r]).ones).ones++z := by
    rw [below,below,below,send.append _ u,e]
    change ∃z,(send c (send (a+d) (r::v)).ones).ones=_++z
    rw [show r::v=[r]++v from rfl,send.append (a+d)]
    change ∃z,(send c ((send (a+d) [r]).ones++_)).ones=_++z
    rw [send.append]
    exact ⟨_,rfl⟩
  cases b
  · exact p 4 3
  exact p 3 4

theorem pair {w : Tape} (h : live w) :
    ∃b r v,below w (first b)=r::v ∧ Spool.safe true [r] := by
  obtain ⟨u,r,v,d,h,e,f⟩ := initial h
  obtain ⟨b,g⟩ : ∃b,good (pass b d r)=true := by
    rcases Bool.or_eq_true_iff.mp (cases20 d r e) with y|y
    · exact ⟨false,y⟩
    exact ⟨true,y⟩
  obtain ⟨z,m⟩ := front (v:=v) (r:=r) f b
  rw [h]
  cases y : pass b d r with
  | nil => rw [y] at g;contradiction
  | cons j a =>
    rw [y] at g m
    refine ⟨b,j,a++z,m,?_⟩
    change allowed true j=true at g
    rw [Spool.safe,List.all_cons,g]
    rfl

theorem grow {u : Tape} (a : Spool.safe true u) (n : Nat) :
    below u (train n)=family u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [train,Action.rep.back,Action.below.append,←train,ih,family]
    exact (Spool.expanded (Spool.side a n).1).2.1

theorem expand {w : Tape} (h : live w) :
    ∃b r,Spool.safe true [r] ∧ ∀n,∃v,
      below w (route b n)=family [r] n++v ∧ 2^n≤(family [r] n).length := by
  obtain ⟨b,r,v,e,a⟩ := pair h
  refine ⟨b,r,a,?_⟩
  intro n
  rw [route,Action.below.append,e,show r::v=[r]++v from rfl,Action.below.product,grow a]
  exact ⟨_,rfl,by simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
    using (Spool.side a n).2⟩


def closed (valid : Tape → Prop) :=
  ∀w,valid w → ∀b,valid (below w (first b))

theorem exceeds (valid : Tape → Prop) (c : closed valid)
    {w : Tape} (a : valid w) (h : live w) (n : Nat) :
    ∃z,valid z ∧ 2^n≤z.length := by
  obtain ⟨b,r,_,f⟩ := expand h
  refine ⟨below w (route b n),?_,?_⟩
  · clear f
    induction n with
    | zero => simpa only [route,show train 0=[] by rfl,List.append_nil] using c w a b
    | succ n ih =>
      rw [route,Spool.train,Action.rep.back,←List.append_assoc,Action.below.append]
      have e : Spool.pulse=first false++first false := rfl
      rw [e,Action.below.append]
      exact c _ (c _ ih false) false
  obtain ⟨v,e,g⟩ := f n
  rw [e,List.length_append];omega

theorem obstruction (valid : Tape → Prop) (c : closed valid)
    (m : Nat) (limit : ∀u,valid u → u.length≤m) (w : Tape) (a : valid w) :
    ¬live w := by
  intro h
  obtain ⟨z,b,g⟩ := exceeds valid c a h m
  have p : m<2^m := Nat.lt_two_pow_self
  exact (Nat.not_lt_of_le (limit z b)) (Nat.lt_of_lt_of_le p g)

end Rule30.ForwardLoom.Bobbin.Fifo.Wind
