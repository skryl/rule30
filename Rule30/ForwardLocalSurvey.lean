import Rule30.ForwardLocalWalker

/-!
The startup walker follows one velocity on all left moves.
On right moves it distinguishes only the first and second search
in a read. A zero has two searches and a one has one. Their total
discount from the base velocity turns out to be exactly equal.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget)
open Pulse (Word)
open ForwardBounce (Desk Read Survey point scale level dock)

inductive Sound (d : Nat) : Desk → Option Bool → Desk → Int → Int → Prop
  | one {a b x y} : probe d a b 1 → ride d 43 112 a b x y → Sound d a (some true) b x y
  | zero {a b c x z y} : probe d a b 2 → ride d 43 112 a b x z →
      probe d b c 1 → ride d 43 84 b c z y → Sound d a (some false) c x y
  | empty {a b c x z y} : probe d a b 2 → ride d 43 112 a b x z →
      probe d b c 4 → ride d 43 84 b c z y → Sound d a none c x y

inductive Load (d : Nat) : Desk → Desk → Int → Int → Prop
  | last {a b x y} : Sound d a none b x y → Load d a b x y
  | step {a b c v x y z} : Sound d a (some v) b x z → Load d b c z y → Load d a c x y

variable {d O n : Nat} {a b c : Desk} {x y z : Int} {u v : Option Bool}
  {Ready : Desk → Prop} {w : Word}

theorem Sound.read (f : Sound d a u b x y) : Read (probe d) a u b := by
  cases f with
  | one f _ => exact .one f
  | zero f _ g _ => exact .zero f g
  | empty f _ g _ => exact .empty f g

theorem Load.survey (f : Load d a b x y) : Survey (probe d) a b := by
  induction f with
  | last f => exact .last f.read
  | step f _ ih => exact .step f.read ih

theorem Sound.unique (h : Fast O d Ready) (f : Sound d a u b x y) (g : Sound d a v c x z) :
    u=v ∧ b=c ∧ y=z := by
  obtain ⟨rfl,rfl⟩ := f.read.unique h.toFollows g.read
  refine ⟨rfl,rfl,?_⟩
  cases f with
  | one p q =>
    cases g with
    | one _ s => exact ((fare p ..).mp q).trans ((fare p ..).mp s).symm
  | zero p q r s =>
    cases g with
    | zero k l _ m =>
      obtain rfl := (probe_unique p k).1
      rw [(fare r ..).mp s,(fare r ..).mp m,(fare p ..).mp q,(fare p ..).mp l]
  | empty p q r s =>
    cases g with
    | empty k l _ m =>
      obtain rfl := (probe_unique p k).1
      rw [(fare r ..).mp s,(fare r ..).mp m,(fare p ..).mp q,(fare p ..).mp l]

theorem Load.unique (h : Fast O d Ready) (f : Load d a b x y) (g : Load d a c x z) :
    b=c ∧ y=z := by
  induction f generalizing c z with
  | last f =>
    cases g with
    | last g => exact (f.unique h g).2
    | step g _ => have := (f.unique h g).1;contradiction
  | step f _ ih =>
    cases g with
    | last g => have := (f.unique h g).1;contradiction
    | step g u =>
      obtain ⟨rfl,rfl⟩ := (f.unique h g).2
      exact ih u

theorem Fast.first (h : Fast O d Ready) (g : Ready a) {t : Bool} (x : Int)
    (v : O+a.time=point false n (t::w)) :
    ∃ b y, Sound d a (some t) b x y ∧ Ready b ∧ O+b.time=point false (n+1) w ∧
      y+896*↑(budget d (2^(3*n)))=x+43*((now d b:Int)-now d a) := by
  cases t
  · have u := ForwardBounce.zero_level false n w
    rw [←v] at u
    obtain ⟨b,r,p,q⟩ := h.obtainNext g u
    rw [ForwardBounce.residue_one] at r
    have m : b.time-a.time=2*2^(3*n) := by rw [Nat.pow_succ] at q;omega
    rw [v,ForwardBounce.zero_date] at q
    have z := ForwardBounce.dock_level false (n+1) w
    rw [←q] at z
    obtain ⟨c,s,i,j⟩ := h.obtainNext p z
    rw [ForwardBounce.residue] at s
    have k : c.time-b.time=8*2^(3*n) := by
      rw [Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl] at j;omega
    rw [q,←ForwardBounce.point_dock] at j
    refine ⟨c,_,.zero r ((fare r 43 x _ 112).mpr rfl) s
      ((fare s 43 _ _ 84).mpr rfl),i,j,?_⟩
    rw [charge,charge,m,k,rate d 2,rate d 8];omega
  rw [ForwardBounce.one_date] at v
  have k := ForwardBounce.dock_level false (n+1) w
  rw [←v] at k
  obtain ⟨b,r,p,q⟩ := h.obtainNext g k
  rw [ForwardBounce.residue] at r
  have m : b.time-a.time=8*2^(3*n) := by
    rw [Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl] at q;omega
  rw [v,←ForwardBounce.point_dock] at q
  refine ⟨b,_,.one r ((fare r 43 x _ 112).mpr rfl),p,q,?_⟩
  rw [charge,m,rate d 8];omega

theorem Fast.last (h : Fast O d Ready) (g : Ready a) (x : Int)
    (v : O+a.time=point false n []) :
    ∃ b y, Sound d a none b x y ∧ O+b.time=8*scale n [] ∧
      b.lag<4*budget d (scale n []) ∧
      y+560*↑(budget d (scale n []))=x+43*((now d b:Int)-now d a) := by
  have u := ForwardBounce.nil_level false n
  rw [←v] at u
  obtain ⟨b,r,p,q⟩ := h.obtainNext g u
  rw [ForwardBounce.residue_one] at r
  rw [v] at q
  have z := ForwardBounce.nil_next false n
  rw [←q] at z
  obtain ⟨c,s,i,j⟩ := h.obtainNext p z
  have l := h.early p z s
  rw [ForwardBounce.residue_two] at s
  have m : b.time-a.time=2*2^(3*n) := by
    rw [Nat.pow_succ] at q;omega
  have k : c.time-b.time=4*2^(3*n) := by
    rw [Nat.pow_add 2 (3*n) 2,show 2^2=4 from rfl] at j;omega
  have y : scale n []=2^(3*n) := by simp [scale,level,Queue.limit]
  refine ⟨c,_,.empty r ((fare r 43 x _ 112).mpr rfl) s
    ((fare s 43 _ _ 84).mpr rfl),?_,?_,?_⟩
  · rw [y]
    rw [ForwardBounce.nil_date,if_neg (by decide)] at v
    omega
  · rw [y]
    rw [Nat.pow_add 2 (3*n) 2,show 2^2=4 from rfl,Nat.mul_comm,rate] at l
    exact l
  rw [charge,charge,m,k,rate d 2,rate d 4,y];omega

theorem Fast.load (h : Fast O d Ready) (g : Ready a) (x : Int)
    (v : O+a.time=point false n w) :
    ∃ b y, Load d a b x y ∧ O+b.time=8*scale n w ∧ b.lag<4*budget d (scale n w) ∧
      y+688*↑(budget d (scale n w))=
        x+43*((now d b:Int)-now d a)+128*↑(budget d (2^(3*n))) := by
  induction w generalizing n a x with
  | nil =>
    obtain ⟨b,y,r,p,q,j⟩ := h.last g x v
    refine ⟨b,y,.last r,p,q,?_⟩
    have e : scale n []=2^(3*n) := by simp [scale,level,Queue.limit]
    rw [←e];omega
  | cons bit w ih =>
    obtain ⟨b,y,r,p,q,j⟩ := h.first g x v
    obtain ⟨c,z,s,u,k,l⟩ := ih p y q
    have e : scale n (bit::w)=scale (n+1) w := by rw [scale,scale,ForwardBounce.level_pop]
    rw [e]
    refine ⟨c,z,.step r s,u,k,?_⟩
    rw [Nat.mul_succ,Nat.pow_add 2 (3*n) 3,show 2^3=8 from rfl,
      Nat.mul_comm _ 8,rate d 8] at l
    omega

end Rule30.ForwardLocal
