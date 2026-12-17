import Rule30.LampTwiceGate

/-!
The physical row eight ticks before a low alarm already contains
both sides of a comparison. Site five holds the newly written value
and site four its old value. The five-cell test is exact at every
ordinary tick, with no phase or clock argument.
-/
namespace Rule30.Quick.LampTwice

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def enabled (u : Row) := u 0=false ∧ armed u=true

def warning (u : Row) := enabled u ∧ u 4≠u 5

variable {x : Nat}

theorem phase (h : Ready x) :
    enabled (run (row x) 7) ↔ Open (run (row x) 7) := by
  let u := run (row x) 7
  have z : u 1=false := by
    unfold u;rw [h.partial 7 (by decide),edge];exact h.at7.1
  have e : u 2=enable (Quick.next x) := by
    unfold u;rw [h.partial 7 (by decide),show (2:Int)=1+↑(1:Nat) by decide,right]
    exact h.at7.2
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(gate_iff _ _).mpr ⟨a,z,?_⟩,b⟩
    change u 2=true
    have c : u 3=true := by
      rw [armed,logic,Bool.and_eq_true] at b
      exact b.1
    cases q : u 2 with
    | true => rfl
    | false =>
      have g : row (Quick.next x) 3=false := h.next.2 (e.symm.trans q)
      rw [←h.pass] at g
      change localRule (u 2) (u 3) (u 4)=false at g
      rw [localRule,q,c] at g
      contradiction
  exact fun p => ⟨((gate_iff _ _).mp p.1).1,p.2⟩

theorem pulse (h : Ready x) :
    warning (run (row x) 7) ↔ mark (Quick.next x)=true := by
  let u := run (row x) 7
  have e : step (set u (u 5))=row (Quick.next x) := by rw [unchanged];exact h.pass
  have f (g : (gate true).fires u) : mark (Quick.next x)=true ↔ armed u=true ∧ u 4≠u 5 := by
    rw [(updated g _ e).2,Bool.and_eq_true]
    cases u 4 <;> cases u 5 <;> simp
  rw [warning,phase h]
  constructor
  · rintro ⟨⟨g,b⟩,m⟩
    exact (f g).mpr ⟨b,m⟩
  intro q
  have a : enable (Quick.next x)=true := by
    rw [mark,Bool.and_eq_true] at q
    exact q.1
  have g : (gate true).fires u := (h.gates true 0 7 (by decide)).mpr ⟨rfl,a⟩
  exact ⟨⟨g,((f g).mp q).1⟩,((f g).mp q).2⟩

theorem reports (h : Ready x) (t : Nat) :
    warning (run (row x) t) ↔ alarm.fires (run (row x) (t+8)) := by
  rw [h.readout]
  by_cases a : t%8=7
  · rw [show (t+8)%8=7 by omega,show (t+8)/8=t/8+1 by omega,
      show t=8*(t/8)+7 by omega,run_add,h.round,pulse (h.stable _)]
    rw [show (8*(t/8)+7)/8=t/8 by omega]
    exact iff_and_self.mpr (fun _ => rfl)
  have e := h.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at e
  have c : run (row x) t 0=true := by
    rw [e,center,clock,Nat.mod_mod,decide_eq_true a]
  exact iff_of_false (fun q => Bool.noConfusion (c.symm.trans q.1.1))
    (fun q => by have := q.1;omega)

theorem saved (h : Ready x) {t : Nat} (p : enabled (run (row x) t)) :
    7≤t ∧ Open (run (row x) t) ∧ run (row x) t 4=run (row x) (t-1) 5 := by
  have e := h.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at e
  have c := p.1
  rw [e,center,clock,Nat.mod_mod] at c
  have a : t%8=7 := by
    apply Classical.byContradiction
    intro q
    rw [decide_eq_true q] at c;contradiction
  obtain ⟨j,rfl⟩ : ∃ j, t=8*j+7 := ⟨t/8,by omega⟩
  rw [run_add,h.round] at p
  rw [run_add,h.round,show 8*j+7-1=8*j+6 by omega,run_add,h.round]
  have q := (phase (h.stable _)).mp p
  exact ⟨by omega,q,previous (h.stable _) q⟩

/-- A low gate occurs eight ticks later exactly when the comparison
is enabled and the most recent update changed the command bit. -/
theorem transition (h : Ready x) (t : Nat) :
    alarm.fires (run (row x) (t+8)) ↔
    enabled (run (row x) t) ∧ run (row x) (t-1) 5≠run (row x) t 5 := by
  rw [←reports h,warning]
  exact and_congr_right fun p => by rw [(saved h p).2.2]

end Rule30.Quick.LampTwice
