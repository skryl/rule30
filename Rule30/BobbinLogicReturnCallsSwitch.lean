import Rule30.BobbinLogicReturnCallsReceiver

/-! A branch of the running program writes the next selector at
its own end, independent of which end is called next. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open Drift (Sends)
set_option Elab.async false

def back (c : Call) := (path c).tail++[0]

def selector (right : Bool) (c : Call) : Tape :=
  if right then Drift.convert (path c) (back c) [] else Drift.command 0 (path c) []

def attach (right : Bool) (c : Option Call) (u : Tape) : Tape :=
  match c with
  | none => u
  | some b => if right then u++selector right b else selector right b++u

def cost (c : Call) := (path c).length

theorem price (c : Call) : cost c=if c.right then 8 else 10 := by
  rcases c with ⟨_|_,_|_⟩ <;> rfl

variable {u v x y : Tape} {c : Call}

theorem pass (right : Bool) (h : Sends (path c) u (path c) v) :
    turns ⟨0,attach right (some c) u⟩ (cost c)=⟨0,v⟩ := by
  cases right
  · have a := (Drift.written 0 (path c) []).run h.1
    rw [h.2,List.nil_append,show Scale.exit 0 (path c)=0 by rcases c with ⟨_|_,_|_⟩ <;> rfl] at a
    exact a
  have b : Sends (path c) (selector true c) (back c) [] :=
    Drift.realizes _ _ _ (by rcases c with ⟨_|_,_|_⟩ <;> rfl)
  have r := h.join b
  have f := Scale.closes (p:=0) (q:=0) (a:=u++selector true c) (i:=path c)
    (by rw [r.1];rcases c with ⟨_|_,_|_⟩ <;> rfl)
  rw [r.2,List.append_nil] at f
  exact f

theorem callLeft (right : Bool) (b : Bool) (next : Option Call)
    (f : Bool → Tape) (g : f b=attach false next x) (s : Stored true v) :
    let c : Call := ⟨false,b⟩
    turns ⟨0,attach right (some c) (box false f++v)⟩ (cost c) =
      ⟨0,attach false next (x++v)⟩ := by
  have h := (box.fires ⟨false,b⟩ f).join (hold ⟨false,b⟩ s)
  change Sends _ _ _ (f b++v) at h
  rw [g] at h
  rw [show attach false next (x++v)=attach false next x++v by
    cases next <;> simp [attach,List.append_assoc]]
  exact pass right h

theorem callRight (right : Bool) (b : Bool) (next : Option Call)
    (f : Bool → Tape) (g : f b=attach true next y) (s : Stored false u) :
    let c : Call := ⟨true,b⟩
    turns ⟨0,attach right (some c) (u++box true f)⟩ (cost c) =
      ⟨0,attach true next (u++y)⟩ := by
  have h := (hold ⟨true,b⟩ s).join (box.fires ⟨true,b⟩ f)
  change Sends _ _ _ (u++f b) at h
  rw [g] at h
  rw [show attach true next (u++y)=u++attach true next y by
    cases next <;> simp [attach,List.append_assoc]]
  exact pass right h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
