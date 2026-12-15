import Rule30.WatchHeadCanalScan

/-! The elapsed time is a chain of actual Queue moves. Any earlier
visit has its own real interval, without inserting any control at
its start or finish. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
open Compass.Pulse (Word)
open CTS (Program)
variable {p : Program} {c : Fast.Clock}

def command (p : Program) (c : Fast.Clock) (t d : Nat) :=
  c.Move p.size (Queue.data p).length (c.row t) d

inductive Path (p : Program) (c : Fast.Clock) : Nat → Nat → Nat → Prop where
  | ready (u : Nat) : Path p c u 0 u
  | step {u d k t : Nat} : command p c u d → Path p c (u+d) k t → Path p c u (k+1) t

theorem path (g : c.Enabled p) {j u : Nat} {w v : Word}
    (h : c.E+u=launch j (w++v)) :
    Path p c u w.length (u+span p j (limit j (w++v)) w) := by
  induction w generalizing j u v with
  | nil => exact .ready _
  | cons a w ih =>
    rw [shift,←Nat.add_assoc]
    refine .step ((c.move g h _).mpr rfl) (ih (v:=v++production p j a) (j:=j+3) ?_)
    rw [←Nat.add_assoc,h,List.cons_append,←List.append_assoc]
    exact (Queue.crossed p j a (w++v)).2

variable (g : c.Enabled p) {u t k : Nat}

include g

theorem Path.finish (h : Path p c u k t) {s : CTS.Config p} (q : c.State s u) :
    u≤t ∧ c.State (iterateSource CTS.next s k) t := by
  induction h generalizing s with
  | ready => exact ⟨Nat.le_refl _,q⟩
  | step a _ ih =>
    have l := ih (((c.transition g q).2 _ a).2)
    exact ⟨by omega,l.2⟩

theorem Path.earlier (h : Path p c u k t) {s : CTS.Config p} (q : c.State s u)
    {m : Nat} (e : m<k) :
    ∃ r d, u≤r ∧ 0<d ∧ r+d≤t ∧ c.State (iterateSource CTS.next s m) r ∧ command p c r d := by
  induction h generalizing s m with
  | ready => omega
  | step a h ih =>
    obtain ⟨l,r⟩ := (c.transition g q).2 _ a
    cases m with
    | zero => exact ⟨_,_,Nat.le_refl _,l,(h.finish g r).1,q,a⟩
    | succ i =>
      obtain ⟨v,d,b,f,j,o,p⟩ := ih r (m:=i) (by omega)
      exact ⟨v,d,by omega,f,j,o,p⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
