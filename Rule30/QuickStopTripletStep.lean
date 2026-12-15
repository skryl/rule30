import Rule30.QuickStopTripletClock

/-! Each nonempty transition consumes one physical bit and conditionally writes 01. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def writing (c : Cfg) := decide (c.phase.val=1) && c.tape.headD false

inductive Rel : Cfg → Row → Prop where
  | done {c x} : CTS.halted c → Done x → Rel c x
  | action {c x} : ¬ CTS.halted c → Ready x → tape x=c.tape →
      append x=writing c → Rel (CTS.next c) (run x 11) → Rel c x
  | drop {x} : Drop x → Rel (config false [false,true]) x
  | write {x} : Write x → Rel (config true [true]) x

variable {x : Row} {c : Cfg} {n z : Nat}

theorem Rel.wait (h : Rel c x) : Ready x := by
  cases h with
  | done _ d => exact d.1
  | action _ p _ _ _ => exact p
  | drop a | write a => exact ⟨a.1.primed.armed,a.1.primed.wait⟩

theorem Rel.read (h : Rel c x) : tape x=c.tape := by
  cases h with
  | done e d => exact d.2.1.trans e.symm
  | action _ _ q _ _ => exact q
  | drop a | write a => exact a.read.1

theorem Rel.stopped (h : Rel c x) (d : CTS.halted c) : Done x := by
  cases h with
  | done _ p => exact p
  | action n _ _ _ _ => contradiction
  | _ => cases d

theorem Rel.step (h : Rel c x) (d : ¬ CTS.halted c) :
    Rel (CTS.next c) (run x 11) := by
  cases h with
  | done a _ => contradiction
  | action _ _ _ _ t => exact t
  | drop p => exact .write p.pop
  | write p => exact .drop p.fill

theorem Rel.appended (h : Rel c x) (d : ¬ CTS.halted c) : append x=writing c := by
  cases h with
  | done a _ => contradiction
  | action _ _ _ e _ => exact e
  | drop p | write p => exact p.read.2

theorem Rel.update (h : Rel c x) (d : ¬ CTS.halted c) :
    tape (run x 11)=(tape x).tail ++ if append x then [false,true] else [] := by
  rw [(h.step d).read,h.read,h.appended d]
  unfold CTS.next writing
  cases e : c.tape with
  | nil => exact False.elim (d e)
  | cons b w =>
    change (if b then w ++ (if c.phase.val=0 then [] else [false,true]) else w)=_
    have g : c.phase.val<2 := c.phase.isLt
    rcases show c.phase.val=0 ∨ c.phase.val=1 by omega with p|p <;>
      cases b <;> simp [p]

-- Check a short transient directly on one complete initial eastern word.
-- The evolving word includes all higher cells. The non-halting control
-- uses the separate two-state invariant and has no transient bound.
def trace : Nat → Cfg → Nat → Bool
  | 0,_,_ => false
  | n+1,c,z =>
    check z && decide (decode (z%2^24)=c.tape) &&
    (if c.tape=[] then call (advance z)
     else decide (pins (z%2^24)=writing c) && trace n (CTS.next c) (advance z))

theorem sound (v : trace n c z=true) : Rel c (seedRow z) := by
  induction n generalizing c z with
  | zero => contradiction
  | succ n ih =>
    rw [trace,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨u,w⟩,e⟩ := v
    have p : tape (seedRow z)=c.tape := by rw [tape,faceSeed,w]
    split at e
    next r => exact .done r ⟨ready u,p.trans r,by rw [replay u,seen,e]⟩
    next r =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at e
      exact .action r (ready u) p (by rw [append,faceSeed,e.1]) (by rw [replay u];exact ih e.2)

end Rule30.Quick.Stop.Free.Port.Triplet
