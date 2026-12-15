import Rule30.QuickLibraryLookupRun

/-!
Two delays per operand pair make one extra high decision move the
pulse by exactly one table entry. All table bits are arbitrary.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace

def script : List Record → List Tile
  | [] => [.merge]
  | d::s => .data d :: .delay :: .delay :: script s

def duration (a : Bool) : List Record → Nat
  | [] => 84
  | d::s => 192+(2*Pace.wait (select a d)+duration (select a d) s)

def capacity (n : Nat) := 20*n+6

def origin (n : Nat) : Int := 25+↑(670*n+116:Nat)

def entry (a : Bool) (s : List Record) := 11+duration a s

def skipCount (a : Bool) (s : List Record) := 20*s.length+5-score a s

def contact (a : Bool) (s : List Record) := entry a s+72*skipCount a s

theorem script_width (s : List Record) : span (script s)=670*s.length+116 := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    rw [script,span,span,span,ih,List.length_cons]
    simp only [Tile.width]
    omega

theorem script_time (a : Bool) (s : List Record) :
    duration a s+24*score a s=480*s.length+84 := by
  induction s generalizing a with
  | nil => rfl
  | cons d s ih =>
    rw [duration,score,List.length_cons]
    have := ih (select a d)
    cases b : select a d <;> rw [b] at this <;> simp [Bool.toNat,Pace.wait] <;> omega

theorem contact_time (a : Bool) (s : List Record) :
    contact a s+96*score a s=1920*s.length+455 := by
  have timing := script_time a s
  have bound := score_bound a s
  unfold contact skipCount entry
  omega

theorem compile (a : Bool) (s : List Record) :
    Cross (script s) (tag a) Pace.pulse (duration a s) := by
  induction s generalizing a with
  | nil => exact Pace.merge a
  | cons d s ih =>
    rw [script,duration]
    exact (Pace.data a d).cons (delays _ (ih (select a d)) 2)

structure Query (x : Row) (a : Bool) (s : List Record) (p : Table) : Prop where
  header : Has x (origin s.length) 32 (launch a)
  body : Bed x (origin s.length) 0 (script s)
  table : Bed x 25 0 (cells p (capacity s.length))

variable {x : Row} {a : Bool} {s : List Record} {p : Table}

theorem Query.arrive (h : Query x a s p) :
    Has (run x (entry a s)) (25+↑(entry a s)) 10 Pace.pulse ∧ Guard x 25 0 (entry a s) := by
  have u := begin h.header
  have g : Guard x (origin s.length) 0 11 :=
    fun t ht => by rw [Nat.zero_add];exact u.2 t ht
  obtain ⟨stop,edge⟩ := (compile a s).pass (h.body.after g) u.1
  have low := h.body.guard g
  rw [script_width,show origin s.length+↑(11:Nat)-↑(670*s.length+116:Nat)=
    25+↑(11:Nat) by unfold origin;omega] at stop edge
  rw [script_width,show origin s.length-↑(670*s.length+116:Nat)=25 by unfold origin;omega] at low
  rw [entry,run_add,show (25:Int)+↑(11+duration a s:Nat)=25+↑(11:Nat)+↑(duration a s) by omega]
  exact ⟨stop,low.concat edge⟩

theorem Query.at_table (h : Query x a s p) :
    Wave (run x (entry a s)) (25+↑(entry a s)) p (capacity s.length) ∧
    ∀ t<entry a s, ¬Pace.marker.fires (run x t) := by
  obtain ⟨pulse,edge⟩ := h.arrive
  have timing := script_time a s
  refine ⟨⟨pulse,(h.table.after edge).phase (by unfold entry;omega)⟩,?_⟩
  intro t ht
  exact still (h.table.after (guard_prefix edge (Nat.le_of_lt ht)))
    (by unfold entry at ht;unfold capacity;omega) (by omega)

theorem Query.at_station (h : Query x a s p) :
    Wave (run x (contact a s)) 0 p (score a s+1) ∧
    ∀ t<contact a s, ¬Pace.marker.fires (run x t) := by
  obtain ⟨wave,quiet⟩ := h.at_table
  have timing := script_time a s
  have bound := score_bound a s
  rw [show capacity s.length=score a s+1+skipCount a s by unfold capacity skipCount;omega] at wave
  obtain ⟨here,late⟩ := wave.travel (by unfold entry skipCount;omega)
  rw [contact,run_add]
  refine ⟨here,?_⟩
  intro t ht
  by_cases e : t<entry a s
  · exact quiet t e
  have u := late (t-entry a s) (by omega)
  rwa [←run_add,show entry a s+(t-entry a s)=t by omega] at u

theorem Query.read (h : Query x a s p) :
    let t := contact a s
    (∀ i<t, ¬Pace.marker.fires (run x i)) ∧ Pace.marker.fires (run x t) ∧
    run x (t+1) (-10)=p (score a s) ∧
    run x (t+13) (-1)=(!(p (score a s))) ∧ run x (t+13) 0=p (score a s) := by
  obtain ⟨here,quiet⟩ := h.at_station
  simp only [run_add]
  exact ⟨quiet,here.gate⟩

end Rule30.Quick.Seven.Library.Braid.Lookup
