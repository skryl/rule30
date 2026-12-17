import Rule30.LampRelayLiteral

/-!
Every literal hit on the remote layout has provenance in the ordinary
run. The preceding register copy and at least one changed operand site
are individually decisive. Eight ticks after the hit, the two register
copies have changed from one to zero. The newly written fourth data
site influences the subsequent instruction through the long recovery.
-/
namespace Rule30.Quick.LampRelay

open LampLoop (Feedback Fresh Reuse)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

/-- The argument is the row eight ticks before a hit. -/
structure Decision (y : Row) : Prop where
  register : Feedback y
  changed : Fresh y (run y 8)
  witness : literal.fires (run y 8)
  before : run y 8 1=true ∧ run y 8 2=true
  after : run y 16 1=false ∧ run y 16 2=false
  reuse : Reuse (run y 16) false

theorem decision {x : Nat} (h : Ready x) (e : LampNand.transferOf false (Quick.next x)=true) :
    Decision (row x) := by
  have a := LampLoop.feedback h e
  have b := a.actual
  have d := LampLoop.pair h.next e
  refine ⟨a,fresh h e,by rw [h.pass,decoded h.next];exact e,
    by rw [h.pass];exact ⟨d.1,d.2.1⟩,?_,?_⟩
  · rw [show 16=8+8 by decide,run_add];exact b.copies
  rw [show 16=8+8 by decide,run_add]
  exact b.reuse ⟨_,h.next,h.pass⟩

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem physical {t : Nat} (e : literal.fires (run (input n g a b u) t)) :
    launch n+8≤t ∧ Decision (run (input n g a b u) (t-8)) := by
  obtain ⟨y,i,rfl,d⟩ := (low n g a b u t).mp e
  have l := later n g a b u d
  cases i with
  | zero => omega
  | succ i =>
    refine ⟨by omega,?_⟩
    have h := ready n g a b u
    rw [show launch n+8*(i+1)-8=launch n+8*i by omega,
      input,←shift,(agrees g a b).mpr y,active,h.round]
    exact decision (h.stable i) d

theorem live (t : Nat) : Program.value g a b=true ↔
    ∃ r, t≤r ∧ r<max t (launch n)+1208 ∧ literal.fires (run (input n g a b u) r) ∧
      Decision (run (input n g a b u) (r-8)) := by
  constructor
  · intro y
    obtain ⟨i,l,k,c⟩ := LampNand.recurring false (ready n g a b u) ((t-launch n+7)/8)
    change i≤(t-launch n+7)/8+150 at k
    have e := (low n g a b u (launch n+8*i)).mpr ⟨y,i,rfl,c⟩
    exact ⟨_,by omega,by omega,e,(physical n g a b u e).2⟩
  rintro ⟨r,_,_,e,_⟩
  exact ((low n g a b u r).mp e).1

end Rule30.Quick.LampRelay
