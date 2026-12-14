import Rule30.DualAdder

/-!
Fix 28 of the 30 rays in the instruction word. The two remaining
cells choose among four maps. One of the two modes applies Rule 30
to both registers and the complemented literal, retaining the center
bit. The other supplies two noninvertible operations.
-/
namespace Rule30.Twin.Dual
open RingScan

def panel (u s : Pair) : Pair :=
  if u.a then Mode.cell.op u.b s
  else ⟨if s.b then !(s.a && u.b) else u.b,s.b && !s.a⟩

theorem codes (u : Pair) :
    (compile (panel u)).val=
      if u.a then (if u.b then 156 else 141) else (if u.b then 53 else 112) := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem switches (u : Pair) :
    ∀ i : Fin 30,word (compile (panel u)) i.val=
      if i.val=2 then u.a else if i.val=13 then u.b else word (compile (panel zero)) i.val := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

def controls (x : Tape) (i : Nat) : Pair := ⟨x (i+42),x (i+53)⟩

theorem pins {p : Program} {k : Nat} {u : Pair} (s : Pair) (h : Nat) (a : p k=panel u) :
    controls (view p s h k) (address k)=u := by
  rw [controls,show address k+42=address k+40+2 by omega,
    show address k+53=address k+40+13 by omega,instruction _ _ _ _ _ (by decide),
    instruction _ _ _ _ _ (by decide),a,switches _ ⟨2,by decide⟩,switches _ ⟨13,by decide⟩]
  rfl

theorem local_step {p : Program} {k : Nat} {u : Pair} (s : Pair) (h : Nat) (a : p k=panel u) :
    let x := view p s h k
    ports (view p s h (k+1)) (address (k+1))=
      panel (controls x (address k)) (ports x (address k)) := by
  dsimp only
  rw [pins _ _ a,update,a]

theorem cell_step {p : Program} {k : Nat} {x : Bool}
    (s : Pair) (h : Nat) (a : p k=panel ⟨true,x⟩) :
    let y := view p s h k
    let v := ports y (address k)
    ports (view p s h (k+1)) (address (k+1))=
      ⟨localRule v.b v.a (!y (address k+53)),v.a⟩ := by
  dsimp only
  have b : view p s h k (address k+53)=x := congrArg Pair.b (pins s h a)
  rw [b,update,a]
  rfl

end Rule30.Twin.Dual
