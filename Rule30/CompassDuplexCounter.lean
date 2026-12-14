import Rule30.CompassDuplexAlarm

/-!
One signed counter with a persistent physical direction bit. The
direction may be selected at input. It remains fixed during execution.
Both directions have the same exact stationary zero detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler

structure State where
  b : Bool
  e : Bool
  y : Int
  deriving DecidableEq, Repr

def orient (b : Bool) (z : Int) := if b then z else -z
def rank (s : State) := orient s.b s.y
def next (s : State) : State := { s with y := s.y + if s.b then 1 else -1 }
def stop (s : State) := s.y=0

theorem rank.next (s : State) : rank (Duplex.next s)=rank s+1 := by
  cases s with
  | mk b e y => cases b <;> simp [rank,Duplex.next,orient] <;> omega

theorem stop.iff (s : State) : stop s ↔ rank s=0 := by
  unfold stop rank orient
  split <;> omega

theorem trajectory (s : State) (n : Nat) :
    iterateSource next s n=⟨s.b,s.e,s.y+orient s.b n⟩ := by
  induction n generalizing s with
  | zero => simp [iterateSource,orient]
  | succ n ih =>
    rw [iterateSource,ih]
    cases s with
    | mk b e y => cases b <;> simp [next,orient] <;> omega

def Fits (u : Port) (b e : Bool) (z : Int) :=
  u.b=b ∧ u.e=e ∧ (u.low:Int)=orient b z%4 ∧ (u.value:Int)=orient b z%8

theorem Port.bounds (u : Port) : u.low<4 ∧ u.value<8 := by
  have a := u.c.toNat_le
  have b := u.d.toNat_le
  have c := (u.f ^^ u.polarity).toNat_le
  unfold Port.value Port.low
  omega

theorem Fits.step (u : Port) (b e : Bool) (z : Int) :
    Fits u.advance b e (z+1) ↔ Fits u b e z := by
  obtain ⟨l,h⟩ := u.bounds
  rw [Fits,Fits,Port.arithmetic,Port.digit]
  change (u.b=b ∧ u.e=e ∧ _ ∧ _) ↔ _
  by_cases p : u.b=b
  · cases b <;> simp [p,orient] <;> omega
  simp [p]

theorem page.fits (b e : Bool) (z : Int) : Fits (raw (page b e z)) b e z := by
  have zero : Fits (raw (page b e 0)) b e 0 := by
    rw [page.zero,seed.raw]
    unfold Fits
    cases b <;> cases e <;> decide
  have step (k : Int) : Fits (raw (page b e (k+1))) b e (k+1) ↔
      Fits (raw (page b e k)) b e k := by
    rw [page.next,Fits.step]
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, z=↑n ∨ z= -↑n := ⟨_,Int.natAbs_eq z⟩
  · induction n with
    | zero => exact zero
    | succ n ih => rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,step];exact ih
  induction n with
  | zero => rw [Int.natCast_zero,Int.neg_zero];exact zero
  | succ n ih =>
    apply (step _).mp
    rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega]
    exact ih

def install (s : State) := world s.b s.e (rank s)
def position (s : State) := 310*rank s

def sample (x : Row) (j : Int) := raw (fun i => x (j+i))

theorem sample.at (s : State) (t : Nat) :
    sample (run (install s) t) (position s+t)=raw (frame (page s.b s.e (rank s)) t) := by
  rw [sample]
  apply congrArg raw
  funext i
  rw [position,install,world.at,show 310*rank s+↑t+i-310*rank s-↑t=i by omega]

theorem read (s : State) :
    let u := sample (install s) (position s)
    u.b=s.b ∧ u.e=s.e ∧ (u.low:Int)=s.y%4 ∧ (u.value:Int)=s.y%8 := by
  have a := sample.at s 0
  rw [run,Int.natCast_zero,Int.add_zero,origin] at a
  have h := page.fits s.b s.e (rank s)
  rw [Fits,show orient s.b (rank s)=s.y by unfold rank orient;split <;>omega] at h
  dsimp only
  rw [a]
  exact h

theorem forever (s : State) (n : Nat) :
    run (install s) (310*n)=install (iterateSource next s n) := by
  rw [trajectory,install,install,world.after]
  rw [show rank ⟨s.b,s.e,s.y+orient s.b n⟩=rank s+↑n by
    cases s with
    | mk b e y => cases b <;> simp [rank,orient] <;> omega]

/-- This gate is live before and after the zero report. -/
theorem operation (s : State) (n : Nat) :
    let live := fun t : Nat => sample (run (install s) t) (position s+t)
    let t := 310*n
    let u := live t
    let q := live (t+2)
    let v := live (t+4)
    let w := live (t+310)
    q.d=(u.d ^^ u.carry) ∧
    v.a=false ∧ v.b=u.b ∧ v.c=u.c ∧ v.d=u.d ∧
    v.e=(u.e ^^ u.carry) ∧ v.f=(u.f ^^ (if u.b then !u.d else u.c && u.d)) ∧
    w=u.advance ∧ w.d=q.d ∧ w.low=(u.low+if u.b then 1 else 3)%4 := by
  simp only [sample.at]
  exact (page.armed s.b s.e (rank s)).transaction n

theorem signal (s : State) (t : Nat) :
    alarm.fires (run (install s) t) ↔ position s+t=0 :=
  alarm.exact ..

theorem zero (s : State) (n : Nat) :
    alarm.fires (run (install s) (310*n)) ↔ (iterateSource next s n).y=0 := by
  rw [signal,trajectory]
  cases s with
  | mk b e y => cases b <;> simp [position,rank,orient] <;> omega

def sim : Simulation next stop alarm where
  Rel s x := x=install s
  finish := by
    rintro s x rfl h
    rw [install,alarm.reaches,(stop.iff s).mp h]
    omega
  advance := by
    rintro s x rfl h
    refine ⟨310,by decide,?_,?_⟩
    · rw [install,install,rank.next,show 310=310*1 by decide,world.after]
      rfl
    intro t ht u
    have p := (signal _ _).mp u
    apply h
    rw [stop.iff]
    unfold position at p
    omega

theorem exact_halt (s : State) : Halts next stop s ↔ alarm.eventually (install s) :=
  sim.correct (show sim.Rel s (install s) from rfl)

theorem outcome (s : State) : alarm.eventually (install s) ↔ rank s≤0 :=
  alarm.reaches ..

end Rule30.Rotor.Front.Pair.Compass.Duplex
