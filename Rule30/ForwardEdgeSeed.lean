import Rule30.ForwardEdgeTurn

/-!
A third pair starts on the two source sites at tick zero. During
the initial scan it follows each letter as announced by the rear
pair. The extra two units at later contacts let the announcement
arrive strictly before the pulse that it selects.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data panel budget code launch)
open CTS (Program)
open Rotor.Front.Pair.Compass.Pulse (Word)
open ForwardBounce (AtLevel level scale point Desk Read)
open ForwardLocal (now probe Fast Locate)
open ForwardDelay (view)

def Seed (x : Row) (z : Port) :=
  z.pose.time=0 ∧ Locate 0 (view x 0 (-2)) z.pose.lag z.pose.scene z.lower

def entry (first : Bool) (n : Nat) (w : Word) :=
  launch (3*n) w + (if first then 0 else 2)*2^(3*n)

def choice (first bit : Bool) := (if first then 8 else 7)+(if bit then 0 else 1)
def finish (first : Bool) := if first then 6 else 5

variable {p : Program} {x : Row} {z y : Port} {O n d : Nat} {a b : Desk}
  {Ready : Desk → Prop} {w : Word} {bit : Bool}

theorem Seed.unique (h : Seed x z) (g : Seed x y) : z=y := by
  obtain ⟨i,j,k⟩ := h.2.unique g.2
  have m := h.1.trans g.1.symm
  cases z with
  | mk a _ =>
    cases y with
    | mk b _ =>
      cases a
      cases b
      simp_all

theorem seed (p : Program) (w : Word) :
    ∃ z, Seed ((code p).row w) z ∧ At p (launch 0 w) z 0 (entry true 0 w) := by
  have h := ForwardBounce.dock_level false 0 w
  change AtLevel (launch 0 w) 0 at h
  have u := face_at (p:=p) (t:=0) (O:=launch 0 w) rfl h
  refine ⟨_,⟨rfl,?_⟩,u⟩
  rw [Queue.encoded]
  exact ForwardLocal.located u.aligned (n:=0) (Nat.zero_le _)

theorem entered (n : Nat) (w : Word) : AtLevel (entry false n w) (3*n) := by
  obtain ⟨a,h⟩ := ForwardBounce.dock_level false n w
  change launch (3*n) w=_ at h
  refine ⟨a+1,?_⟩
  rw [entry,h,if_neg (by decide),Nat.mul_comm 2 (2^(3*n)),←Nat.mul_add]
  congr 1

theorem select (first bit : Bool) (n : Nat) (w : Word) :
    entry first n (bit::w)+(2*choice first bit+1)*2^(3*n)=entry false (n+1) w := by
  have h := Queue.pop (3*n) bit w
  rw [entry,entry,Nat.mul_succ,←h,Nat.pow_add 2 (3*n) 3,show 2^3=8 from rfl]
  cases first <;> cases bit <;> simp [choice,Queue.skip,Nat.pow_succ] <;> omega

theorem end_select (first : Bool) (n : Nat) :
    entry first n []+(2*finish first+1)*2^(3*n)=14*scale n [] := by
  rw [entry,Queue.vacant,scale,show level n []=3*n by simp [level,Queue.limit]]
  cases first <;> simp [finish] <;>omega

theorem end_level (n : Nat) (w : Word) : AtLevel (14*scale n w) (level n w+1) := by
  exact ⟨3,by rw [Nat.pow_succ,scale];omega⟩

theorem early_read (h : Fast O d Ready) (g : Ready a)
    (v : O+a.time=point false n (bit::w)) (r : Read (probe d) a (some bit) b) :
    b.lag<budget d (2^(3*(n+1))) := by
  cases r with
  | one r =>
    rw [ForwardBounce.one_date] at v
    have z := ForwardBounce.dock_level false (n+1) w
    rw [←v] at z
    exact h.early g z r
  | zero r s =>
    have u := ForwardBounce.zero_level false n w
    rw [←v] at u
    obtain ⟨_,t,l,m⟩ := h.obtainNext g u
    obtain rfl := (h.unique t r).1
    rw [v,ForwardBounce.zero_date] at m
    have z := ForwardBounce.dock_level false (n+1) w
    rw [←m] at z
    exact h.early l z s

end Rule30.ForwardEdge
