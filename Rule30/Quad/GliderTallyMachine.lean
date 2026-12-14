import Rule30.Quad.GliderTallyPaths
import Rule30.Quad.GliderTallyBank

/-! One pass hands the next record a new marker and the corresponding
phase of the entire waiting half-line. A running signed count is
represented by an additional delay of 46 ticks per unit. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet
open Table (Stable)

def delta : Card → Bool → Int
  | .probe _ _,_ => 0
  | .gain,q => ↑q.toNat
  | .spend,q => ↑q.toNat-1

theorem timing (c : Card) (q : Bool) :
    (↑(duration c q) : Int) = 1932+23*((value c).toNat: Int)-23*↑q.toNat+46*delta c q := by
  cases c with
  | probe a b => cases a <;> cases b <;> cases q <;> decide
  | _ => cases q <;> decide

theorem phase_step (c : Card) (q : Bool) :
    (phase q + duration c q)%46=phase (value c)%46 := by
  cases c with
  | probe a b => cases a <;> cases b <;> cases q <;> decide
  | _ => cases q <;> decide

structure Machine (x : Row) (j : Int) (q : Bool) (s : Stream) : Prop where
  mark : Mark x j q
  bank : Bank x j (phase q) s

structure Done (x : Row) (j : Int) (t : Nat) (q : Bool) (s : Stream) : Prop where
  quiet : Stable x j 44 t
  ready : Machine (frame x t) j q s

variable {x y : Row} {j k : Int} {s : Stream} {q v : Bool} {t u : Nat}

theorem handoff (h : Bank x j (phase q) s) (p : Stable x j 44 t)
    (m : Mark (frame x t) j v) (e : (phase q+t)%46=phase v%46) : Done x j t v s :=
  ⟨p,m,(h.wait (phase_zero q) p).align e⟩

theorem Machine.step (h : Machine x j q s) :
    Done x (j-2524) (duration (s 0) q) (value (s 0)) (rest s 1) := by
  have m : Mark x (j-2524+2524) q := by rw [Int.sub_add_cancel];exact h.mark
  obtain ⟨a,b⟩ := passage h.bank.first m
  exact handoff h.bank.tail a b (phase_step _ _)

theorem Machine.memory (h : Machine x j q s) (i : Nat) :
    let z := frame x (duration (s 0) q)
    let r := slot j (1+i)
    x (r+2435)=q ∧ x (r+2467)=q ∧ z (r+2435)=value (s 0) ∧ z (r+2467)=value (s 0) := by
  have a : Stored x (slot j (1+i)) (s (1+i)) q := h.bank _
  have b : Stored (frame x (duration (s 0) q)) (slot j (1+i)) (s (1+i)) (value (s 0)) := by
    rw [show slot j (1+i)=slot (j-2524) i by unfold slot;omega]
    exact h.step.ready.bank i
  exact ⟨a.active.1,a.active.2,b.active⟩

theorem Done.atPhase (h : Done x j t q s) (g : Bank x j 0 s) (i : Nat) (hi : i≤t) :
    Bank (frame x i) j i s := by
  have p := g.wait (by decide) (t:=i) (fun k hk => h.quiet k (by omega))
  rwa [Nat.zero_add] at p

theorem quietAppend (h : Stable x j 44 t) (e : t%23=0)
    (g : Stable (frame x t) j 44 u) : Stable x j 44 (t+u) := by
  apply h.append
  intro i hi
  rw [Nat.add_assoc]
  exact (g i hi).replace (Nat.le_refl _) (by
    rw [show Table.line (44+i)=Table.line (44+(t+i)) from clock_eq (r:=i) (s:=t+i) (by omega)]
    unfold agree
    simp)

theorem rest_add (s : Stream) (n m : Nat) : rest (rest s n) m=rest s (n+m) := by
  funext i
  rw [rest,rest,rest,Nat.add_assoc]

theorem Done.append (h : Done x j t q s) (g : Done (frame x t) (j-2524) u v (rest s 1))
    (base : Bank x j (phase false) s) (e : t%23=0) :
    Done x (j-2524) (t+u) v (rest s 1) := by
  exact ⟨quietAppend (base.quiet h.quiet) e g.quiet,by rw [add];exact g.ready⟩

end Rule30.Quad.Glider.Tally
