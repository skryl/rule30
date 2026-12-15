import Rule30.DoubleRelayPulseSerialTap
import Rule30.DoubleRelayPulseHop
import Rule30.DoubleRelayWireTaps

/-! A single probe reads each live gate, then a single column until
the chime. Sample windows are disjoint at successive openings. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
open Rotor.Front Ruler Routing.Op
open OutPort (Digit Armed)
set_option Elab.async false


abbrev Film := Nat → Row
abbrev Log := List (Bool × Digit)
def movie (x : Row) : Film := run x
def skip (f : Film) (n : Nat) : Film := fun t => f (n+t)
def tap (f : Film) (s : Int) : Signal := fun t => f t (s-11)
def log : Tape → Bool → Log
  | [],_ => []
  | d::ds,q => (q,d)::log ds (OutPort.sign d q)

inductive Read : Film → Int → Nat → Log → Bool → Prop where
  | done {f s} (h : tap f s 1=true) : Read f s 0 [] (f 0 s)
  | more {f s a d t es q} (h : tap f s 1=false) (p : Bell (tap f s) a d)
      (g : Read (skip f (a+7)) (s-9) t es q) :
      Read f s (a+7+t) ((f 0 s,d)::es) q

variable {x : Row} {m : Nat} {q : Bool} {ds : Tape} {d : Digit}

theorem Read.unique {f : Film} {s : Int} {u v : Nat} {es vs : Log} {r : Bool}
    (p : Read f s u es q) (g : Read f s v vs r) : u=v ∧ es=vs ∧ q=r := by
  induction p generalizing v vs r with
  | done h =>
    cases g with
    | done _ => exact ⟨rfl,rfl,rfl⟩
    | more e _ _ => simp [e] at h
  | more h a _ ih =>
    cases g with
    | done e => simp [e] at h
    | more _ z b =>
      obtain ⟨rfl,rfl⟩ := a.unique z
      obtain ⟨rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl⟩

theorem shift (x : Row) (t : Nat) : skip (movie x) t=movie (run x t) := by
  funext j
  exact run_add x _ _

theorem read (h : At m x ds q) :
    Read (movie x) (site m ds.length) (13*ds.length) (log ds q) (flow ds q) := by
  induction ds generalizing x q with
  | nil =>
    rw [flow,log,←h.bit]
    exact .done (first h)
  | cons d ds ih =>
    have v := ih h.next
    rw [←shift,←drift m ds.length] at v
    have r := hear h
    have b : movie x 0 (site m (d::ds).length)=q := h.bit
    have a := Read.more (f:=movie x) (s:=site m (d::ds).length)
      (d:=d) (a:=6) (show tap (movie x) (site m (d::ds).length) 1=false from first h)
        ⟨r.yes,r.no,r.read⟩ v
    rw [b] at a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (13*ds.length),log,flow]
    exact a

theorem contents (ds : Tape) (q : Bool) : (log ds q).map Prod.snd=ds := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih => rw [log,List.map_cons,ih]

end Rule30.Two.Feedback.Five.Watch.Wire.Pulse.Serial
