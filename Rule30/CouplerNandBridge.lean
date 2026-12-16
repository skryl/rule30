import Rule30.CouplerNand

/-! Project the certified packet and lock paths to any prefix in
either route. The front of their first difference carries the NAND
output to site 8 at tick 43 for either choice of second tap. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet hiding check
namespace Nand

private def current (d : Stage) : List Stage → Nat → Stage
  | _,0 => d
  | [],_+1 => d
  | e::es,n+1 => current e es n

private def ok (fire : Bool) (t : Nat) (d : Stage) (ds : List Stage) :=
  if fire then check t d ds else silence t d ds

private theorem follow {x : Row} {b : Int} {t : Nat} {d : Stage} {ds : List Stage}
    {fire : Bool} (h : Lower x b t) (p : d.holds x b) (q : ok fire t d ds=true)
    (n : Nat) (l : n≤ds.length) :
    Lower (run x n) b (t+n) ∧ (current d ds n).holds (run x n) b := by
  induction n generalizing x t d ds with
  | zero => cases ds <;> exact ⟨h,p⟩
  | succ n ih =>
    cases ds with
    | nil => simp at l
    | cons e es =>
      have z : d.valid e t=true ∧ ok fire (t+1) e es=true := by
        cases fire <;> simpa only [ok,Bool.false_eq_true,↓reduceIte,check,silence,
          Bool.and_eq_true] using q
      obtain ⟨_,a,g⟩ := Stage.advance h p z.1
      have r := ih a g z.2 (by simpa using l)
      rw [current,show n+1=1+n by omega,run_add,←Nat.add_assoc]
      exact r

private theorem cell (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i l
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private def route (p : Bool) (n : Nat) :=
  current (if p then rise else flat) (if p then risePath else flatPath) n

variable {x : Row} {d : Int}

private theorem along (g : Wire x d) (n : Nat) (h : n≤41) :
    Lower (run x n) d (4+n) ∧ (route (x (d+29)) n).holds (run x n) d := by
  cases e : x (d+29)
  · have s := (((g.2.1.append (cell x _)).append (cell x _)).append (cell x _)).append (cell x _)
    obtain ⟨a,b⟩ := g.2.2 e
    rw [show d+1+↑(28:Nat)=d+29 by omega,show d+1+↑(28+1:Nat)=d+30 by omega,
        show d+1+↑(28+1+1:Nat)=d+31 by omega,show d+1+↑(28+1+1+1:Nat)=d+32 by omega,
        e,a,b] at s
    have r : flat.holds x d := by
      cases z : x (d+32) <;> rw [z] at s
      · exact ⟨8,by decide,s⟩
      exact ⟨40,by decide,s⟩
    exact follow (ds:=flatPath) (fire:=false) g.1 r flatOK n (Nat.le_trans h (by decide))
  have s := (g.2.1.append (cell x _)).append (cell x _)
  rw [show d+1+↑(28:Nat)=d+29 by omega,show d+1+↑(28+1:Nat)=d+30 by omega,e] at s
  have r : rise.holds x d := by
    cases z : x (d+30) <;> rw [z] at s
    · exact ⟨17,by decide,s⟩
    exact ⟨49,by decide,s⟩
  exact follow (ds:=risePath) (fire:=true) g.1 r riseOK n (Nat.le_trans h (by decide))

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def port (p : Bool) := if p then 0x59c else 0xf1c

theorem Wire.bridge (g : Wire x d) :
    Lower (run x 41) d 45 ∧ Has (run x 41) (d+1) 12 (port (x (d+29))) := by
  have z : ∀ p : Bool, let r := route p 41
      12≤r.width ∧ ∀v∈r.free, agree 12 (r.val v) (port p)=true := by decide +kernel
  have a := along g 41 (by decide)
  obtain ⟨v,k,w⟩ := a.2
  exact ⟨a.1,w.replace (z _).1 ((z _).2 v k)⟩

theorem Wire.carrier (g : Wire x d) : run x 41 (d+8)=x (d+29) := by
  have h := g.bridge.2 7 (by decide)
  rw [show d+1+↑(7:Nat)=d+8 by omega] at h
  rw [←h];cases x (d+29) <;> decide

end Nand
end Rule30.Coupler
