import Rule30.CopperGuardLattice

/-! All accepted eastern words can be loaded directly against the
periodic western support. Hidden state choices are proof witnesses.
The row evolves by the ordinary Rule 30 update. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false

variable {α : Type} {g : Graph α} {v w : Nat → α} {t : Nat} {a : Int} {x : Row}

def seed (g : Graph α) (v : Nat → α) (a : Int) : Row :=
  fun i => if i<a then bit (2+(i-a)) else cell (g.code (v (i-a).toNat))

def Matches (g : Graph α) (v : Nat → α) (x : Row) (a : Int) (t : Nat) :=
  Base x a (2+39*↑t) ∧ ∀i : Nat,x (a+↑i)=cell (g.code (v i))

def Installation (g : Graph α) (v w : Nat → α) :=
  Lifts g ∧ Wall g w ∧ Walk g.east v ∧ v 0=w 0

theorem inserted (g : Graph α) (v : Nat → α) (a : Int) :
    Matches g v (seed g v a) a 0 := by
  constructor
  · simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero]
    exact fun _ l => if_pos l
  intro i
  rw [seed,if_neg (by omega),show (a+↑i-a).toNat=i by omega]

theorem Matches.next (m : Matches g v x a t) (q : Square g v w)
    (u : g.code (v 0)=target t) (d : g.code (w 0)=target (t+1)) :
    Matches g w (step x) a (t+1) := by
  have r : x a=cell (target t) := by simpa [u] using m.2 0
  constructor
  · have e := m.1.next (d:=false) (.inr (r ▸ (Dual.rim t).1))
    rwa [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at e
  intro i
  rw [step,m.2,show a+↑i+1=a+↑(i+1:Nat) by omega,m.2]
  cases i with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,m.1 _ (by omega),
      show 2+39*↑t+(a-1-a)=2+39*↑t-1 by omega,←(Dual.rim t).2,←u,←d,←(q.2 0).2]
    exact Dual.laws.2 _ _ _
  | succ i =>
    rw [show a+↑(i+1:Nat)-1=a+↑i by omega,m.2]
    exact q.advance i

theorem Installation.grid (h : Installation g v w) (a : Int) (t : Nat) :
    ∃z,Walk g.east z ∧ z 0=w t ∧ Matches g z (run (seed g v a) t) a t := by
  obtain ⟨l,r,e,c⟩ := h
  induction t with
  | zero => exact ⟨v,e,c,inserted ..⟩
  | succ t ih =>
    obtain ⟨z,b,d,m⟩ := ih
    obtain ⟨y,u,q⟩ := l.next b (d ▸ r.1 t : g.time (z 0) (w (t+1)))
    exact ⟨y,q.1,u,m.next q (by rw [d,r.2]) (by rw [u,r.2])⟩

theorem Installation.traceEq (h : Installation g v w) (a : Int) :
    trace (seed g v a) a=target := by
  funext t
  obtain ⟨z,b,c,m⟩ := h.grid a t
  obtain ⟨_,_,q⟩ := h.1.next b (c ▸ h.2.1.1 t : g.time (z 0) (w (t+1)))
  have u := m.2 0
  have d := m.2 1
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [Int.natCast_one] at d
  rw [trace,u,d,←h.2.1.2 t,←c]
  exact q.matching 0

theorem Installation.silent (h : Installation g v w) (a : Int) :
    Ready (run (seed g v a) 11) a ∧ ∀k,¬Low (run (seed g v a) 11) a k := by
  have s (k : Nat) : Compact.Survives (run (seed g v a) 11) a (k+1) :=
    Dual.read (inserted g v a).1 (n:=11*(k+2)) (fun t _ => congrFun (h.traceEq a) t)
      (Nat.le_refl _)
  exact ⟨(s 0).1,fun k => (s k).2 _ (by omega)⟩

end Rule30.Copper.GuardLattice
