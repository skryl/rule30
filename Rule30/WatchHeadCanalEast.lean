import Rule30.WatchHeadCanalAgeRun
import Rule30.Locality

/-! How far west can a moving tap extend? Any periodic left
tail suffices, with no temporal return assumption on that tail.
The right tail and the choice of clock period are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
open Fast (Clock)
open Compass.Pulse (Word)
open Ruler (frame)

structure Tail (x : Row) (b : Int) (l : Nat) : Prop where
  positive : 0<l
  west : ∀ i<b, x (i-↑l)=x i

theorem periodic (e : Encoding) (w : Word) :
    Tail (e.row w) (e.start w) e.left.bits.length := by
  refine ⟨e.left.positive,?_⟩
  intro i h
  rw [Encoding.row,if_pos (by omega),Encoding.row,if_pos h,
    show (e.start w-(i-↑e.left.bits.length)-1).toNat=
      (e.start w-i-1).toNat+e.left.bits.length by omega]
  simp [Period.read]

variable {x : Row} {b i : Int} {l t j u : Nat} {c : Clock} {v : Word}

theorem Tail.advanced (g : Tail x b l) (t : Nat) : Tail (Rule30.run x t) (b-↑t) l := by
  induction t with
  | zero => simpa only [Rule30.run,Int.natCast_zero,Int.sub_zero] using g
  | succ t ih =>
    refine ⟨g.positive,?_⟩
    intro i h
    rw [Rule30.run,Rule30.step,Rule30.step,
      show i-↑l-1=i-1-↑l by omega,show i-↑l+1=i+1-↑l by omega,
      ih.west _ (by omega),ih.west _ (by omega),ih.west _ (by omega)]

theorem Tail.front (g : Tail x b l) (h : Rightmost (frame x t) x i) :
    b≤i+↑l+2*↑t := by
  apply Int.le_of_not_gt
  intro e
  have a := h.2 (i+↑l) (by have := g.positive;omega)
  rw [frame,←(g.advanced t).west (i+↑l+↑t) (by omega),
    ←g.west (i+↑l) (by omega),show i+↑l+↑t-↑l=i+↑t by omega,Int.add_sub_cancel] at a
  exact h.1 a

theorem Tail.tap (g : Tail c.x b l) (j : Nat) :
    b≤c.tap j+↑l+2*↑(c.P*2^j:Nat) :=
  g.front (c.change j)

def position (c : Clock) (j u : Nat) : Int := c.tap (j+1)+↑(c.P*u:Nat)

theorem Tail.bound (g : Tail c.x b l) (j u : Nat) :
    b+↑(c.P*u:Nat)≤position c j u+↑l+4*↑(c.P*2^j:Nat) := by
  have h := g.tap (j+1)
  rw [Nat.pow_succ,←Nat.mul_assoc] at h
  unfold position
  omega

theorem Tail.balance (g : Tail c.x b l) (a : c.E+u=launch j v) (r : 3≤body v) :
    b+↑(c.P*2^j*(body v-3):Nat)≤position c j u+↑l+↑(c.P*c.E:Nat) := by
  have h := congrArg (fun n => c.P*n) a
  dsimp only at h
  rw [formula,←Nat.mul_assoc,Nat.mul_add,Nat.mul_add,Nat.mul_one] at h
  have d := Nat.mul_le_mul_left (c.P*2^j) r
  rw [Nat.mul_sub]
  have := g.bound j u
  omega

theorem Tail.live (g : Tail c.x b l) (a : c.E+u=launch j v) (r : v≠[]) :
    b+↑(c.P*2^j:Nat)≤position c j u+↑l+↑(c.P*c.E:Nat) := by
  have d : 4≤body v := by
    cases v with
    | nil => contradiction
    | cons => rw [body];omega
  have h := g.balance a (by omega)
  have := Nat.le_mul_of_pos_right (c.P*2^j) (by omega : 0<body v-3)
  omega

theorem Tail.speed (g : Tail c.x b l) (a : c.E+u=launch j v) (r : v≠[]) :
    5*b+↑(c.P*u:Nat)≤5*(position c j u+↑l)+4*↑(c.P*c.E:Nat) := by
  have h := g.live a r
  have := g.bound j u
  omega

theorem Tail.one (g : Tail c.x b l) (a : c.E+u=launch j v) (r : v.head?=some true) :
    7*b+3*↑(c.P*u:Nat)≤7*(position c j u+↑l)+4*↑(c.P*c.E:Nat) := by
  have d : 6≤body v := by
    cases v with
    | nil => contradiction
    | cons x t =>
      have e : x=true := Option.some.inj r
      rw [body,e];simp
  have h := g.balance a (by omega)
  have := g.bound j u
  have := Nat.mul_le_mul_left (c.P*2^j) (by omega : 3≤body v-3)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
