import Rule30.TagRelayPermitEdit

/-! The physical pin is a permit for the entire current appendant.
The program compiler receives only the cyclic rule table. Its proof
uses the capacity bound on the actual trajectory, even if an unused
appendant is arbitrarily long. -/
namespace Rule30.TagRelay.Permit
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape input fits Fits)
open HiddenTile.Ivy.Fifo (Word line table cursor takeOne tick)

def card (u : Word) : Value := if tape (input u)=u then input u else 4
def compile (p : CTS.Program) : Script := fun k => card (table p k)
def Loaded (x : Row) (p : CTS.Program) (w : Word) := Ready x (compile p) 0 (input w)
def issue (u w : Word) (v : Bool) : Word := if v then w.tail ++ u else w.tail

/-- Set exactly one permission, keeping every appendant and every
subsequent shift unchanged. -/
def diagnostic (p : CTS.Program) (w : Word) (k : Nat) (b : Bool) : Nat → Word
  | 0 => w
  | n+1 =>
    let r := diagnostic p w k b n
    if n=k then issue (table p n) r b else takeOne (table p n) r

def Bounded (p : CTS.Program) (w : Word) (k : Nat) (v : Bool) :=
  ∀n,fits (diagnostic p w k v n)

variable {p : CTS.Program} {w u : Word} {x : Row} {k : Nat} {v : Bool}

private theorem drop (g : fits w) : fits w.tail := by
  rw [←g]
  generalize input w=i
  unfold fits
  decide +revert +kernel

private theorem suffix (r : Word) (g : fits (r++u)) : fits u := by
  induction r with
  | nil => exact g
  | cons b r h =>
    apply h
    simp only [List.cons_append] at g
    have d := drop g
    rw [List.tail_cons] at d
    exact d

theorem issued (g : fits w) (h : fits (issue u w v)) :
    write (card u) (input w) v=input (issue u w v) := by
  rw [write,g]
  cases v
  · simp [issue]
  change fits (w.tail++u) at h
  have a := suffix _ h
  have z : (w.tail++u).length≤3 := by
    rw [←h]
    exact (by decide : ∀i : Value,(tape i).length≤3) _
  simp only [List.length_append,List.length_tail] at z
  simp [card,show tape (input u)=u from a,issue,z]

theorem asHead (g : fits w) : head (input w)=w.head?.getD false := by
  rw [head,g.bits.1,Bool.not_not]

private theorem pop (u w : Word) : issue u w (w.head?.getD false)=takeOne u w := by
  cases w with
  | nil => rfl
  | cons b t => cases b <;> rfl

theorem taken (g : fits w) (h : fits (takeOne u w)) :
    next (card u) (input w)=input (takeOne u w) := by
  rw [next,asHead g,←pop]
  exact issued g (by rw [pop];exact h)

theorem stateAt (g : Fits p w) (n : Nat) :
    state (maps (compile p)) 0 (input w) n=input (line p w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,Nat.zero_add,ih,maps,compile,Ivy.Fifo.tick]
    exact taken (g n) (by rw [←Ivy.Fifo.tick];exact g _)

theorem diagnostic.before (p : CTS.Program) (w : Word) (k : Nat) (v : Bool)
    {j : Nat} (l : j≤k) : diagnostic p w k v j=line p w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diagnostic,if_neg (by omega),ih (by omega),Ivy.Fifo.tick]

theorem diagnostic.at (p : CTS.Program) (w : Word) (k : Nat) (v : Bool) :
    diagnostic p w k v (k+1)=issue (table p k) (line p w k) v := by
  rw [diagnostic,if_pos rfl,diagnostic.before _ _ _ _ (by omega)]

theorem alteredAt (g : Fits p w) (b : Bounded p w k v) (n : Nat) :
    altered (compile p) (input w) k v n=input (diagnostic p w k v n) := by
  by_cases e : n≤k
  · rw [altered,if_pos e,stateAt g,diagnostic.before _ _ _ _ e]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤n by omega)
  rw [altered.later]
  induction j with
  | zero =>
    rw [Nat.add_zero,state,out,stateAt g,diagnostic.at]
    exact issued (g k) (by rw [←diagnostic.at];exact b _)
  | succ j ih =>
    rw [state,ih (by omega),←Nat.add_assoc,diagnostic,if_neg (by omega),maps,compile]
    apply taken (b _)
    have e' := b (k+1+j+1)
    rw [diagnostic,if_neg (by omega)] at e'
    exact e'

theorem cyclic (p : CTS.Program) : Repeated (compile p) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  rw [compile,compile,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem installation (p : CTS.Program) : ∃e : Encoding,Common e ∧ ∀w,Loaded (e.row w) p w :=
  periodic (cyclic p)

theorem Loaded.raw (h : Loaded x p w) (g : Fits p w) (k : Nat) :
    run x (period*k) 4=(!(line p w k).head?.getD false) ∧
    run x (period*k) 6=(line p w k)[1]?.getD false ∧
    run x (period*k) 7=(line p w k)[2]?.getD false := by
  have e := Packet.cells (Ready.after h k)
  rw [stateAt g] at e
  exact ⟨e.1.trans (g k).bits.1,e.2.1.trans (g k).bits.2.1,e.2.2.trans (g k).bits.2.2⟩

theorem Loaded.gate (h : Loaded x p w) (g : Fits p w) (k : Nat) :
    pin x k=(line p w k).head?.getD false ∧
    line p w (k+1)=issue (table p k) (line p w k) (pin x k) := by
  have a := Ready.grant h k
  rw [Home.orbit,(h.raw g k).1,Bool.not_not] at a
  exact ⟨a,by rw [a,pop,Ivy.Fifo.tick]⟩

theorem Loaded.amount (h : Loaded x p w) (g : Fits p w) (k : Nat) :
    (line p w (k+1)).length=(line p w k).tail.length +
      (pin x k).toNat*(table p k).length := by
  rw [(h.gate g k).2]
  cases a : pin x k <;> simp [issue]

theorem Loaded.kept (h : Loaded x p w) (g : Fits p w) (k : Nat) (v : Bool) :
    let z := change x k v
    z 3379=v ∧ (!z 3380 || (z 3377 && !z 3373))=(line p w k)[1]?.getD false ∧
      z 3377=(line p w k)[2]?.getD false := by
  have u := Ready.replace h k v
  rw [stateAt g] at u
  have r := u.kept
  rw [(g k).bits.2.1,(g k).bits.2.2] at r
  exact ⟨u.pin,r⟩

/-- Forcing the observed bit at a single site changes the number of
issued digits. This conclusion requires only the immediate replacement
to fit, with no assumption on later edited queue lengths. -/
theorem Loaded.force (h : Loaded x p w) (g : Fits p w)
    (a : fits (issue (table p k) (line p w k) v)) :
    Ready (edited x k v (period*(k+1))) (compile p) (k+1)
      (input (issue (table p k) (line p w k) v)) := by
  have r := Ready.restored h k v (k+1)
  rw [altered,if_neg (by omega),Nat.sub_self,state,out,stateAt g] at r
  rw [←issued (g k) a]
  exact r

theorem Loaded.editedRaw (h : Loaded x p w) (g : Fits p w) (b : Bounded p w k v) (j : Nat) :
    let y := edited x k v (period*j)
    let z := diagnostic p w k v j
    y 4=(!z.head?.getD false) ∧ y 6=z[1]?.getD false ∧ y 7=z[2]?.getD false := by
  have e := Packet.cells (Ready.restored h k v j)
  rw [alteredAt g b] at e
  exact ⟨e.1.trans (b j).bits.1,e.2.1.trans (b j).bits.2.1,e.2.2.trans (b j).bits.2.2⟩

end Rule30.TagRelay.Permit
