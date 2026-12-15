import Rule30.CompassBellApertureSevenRippleSingle

/-!
A slot either executes an ordinary command or opens a diagnostic
copy at the generated state. Every diagnostic copy uses an identity
word in the original installation. The external Boolean selects
whether to flip the single generated cell at its read time.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ripple
open Twist (Command remaining)

inductive Slot where
  | ordinary (g : Command)
  | probe (edit : Bool)

def physical : Slot → Command
  | .ordinary g => g
  | .probe _ => keep
def effect : Slot → Command
  | .ordinary g => g
  | .probe e => Twist.toggle e
def code (cs : List Slot) := cs.map physical
def value (cs : List Slot) (b : Bool) := Twist.final (cs.map effect) b

def log : List Slot → Bool → List (Bool × Bool)
  | [],_ => []
  | .ordinary g::cs,b => log cs (Twist.next g b)
  | .probe e::cs,b => (b,e)::log cs (b ^^ e)

def inject (s : Row) (r : Nat) (e : Bool) :=
  if e then flip (run s 28) (site r) else run s 28

def play (r : Nat) : List Slot → Row → Row
  | [],s => s
  | .ordinary _::cs,s => play r cs (run s 280)
  | .probe e::cs,s => play r cs (run (inject s (remaining r (code cs)) e) 252)

def Observed (r : Nat) : List Slot → Bool → Row → Prop
  | [],_,_ => True
  | .ordinary a::cs,b,s =>
      (∀ i<280,¬alarm.fires (run s i)) ∧ Observed r cs (Twist.next a b) (run s 280)
  | .probe e::cs,b,s =>
      let j := remaining r (code cs)
      let x := inject s j e
      (∀ i<28,¬alarm.fires (run s i)) ∧ run s 28 (site j)=b ∧
      (∀ i<252,¬alarm.fires (run x i)) ∧ Observed r cs (b ^^ e) (run x 252)

variable {s : Row} {r : Nat} {cs : List Slot} {b : Bool} {g : Command}

theorem State.inspect (e : Bool) (h : State s r (keep::code cs) b g) :
    let j := remaining r (code cs)
    let x := inject s j e
    (∀ i<28,¬alarm.fires (run s i)) ∧ run s 28 (site j)=b ∧
    ∃ y,Gap x 252 y ∧ State y r (code cs) (b ^^ e) g := by
  obtain ⟨q,v,y,k,z⟩ := h.toggle
  refine ⟨q,v,?_⟩
  cases e
  · obtain ⟨x,p,u⟩ := h.dispatch
    have t : Twist.next keep b=(b ^^ false) := by cases b <;> rfl
    rw [t] at u
    refine ⟨x,?_,u⟩
    change Gap (run s 28) 252 x
    constructor
    · rw [←run_add];exact p.eq
    intro i l
    rw [←run_add];exact p.silent _ (by omega)
  exact ⟨y,k,by simpa using z⟩

theorem State.execute (h : State s r (code cs) b g) :
    Observed r cs b s ∧ State (play r cs s) r [] (value cs b) g := by
  induction cs generalizing b s with
  | nil => exact ⟨trivial,h⟩
  | cons a cs ih =>
    cases a with
    | ordinary a =>
      change State s r (a::code cs) b g at h
      obtain ⟨x,p,u⟩ := h.dispatch
      obtain ⟨v,k⟩ := ih u
      dsimp only [Observed,play]
      rw [p.eq]
      exact ⟨⟨p.silent,v⟩,k⟩
    | probe e =>
      change State s r (keep::code cs) b g at h
      obtain ⟨q,f,x,p,u⟩ := h.inspect e
      obtain ⟨v,k⟩ := ih u
      have a : value (.probe e::cs) b=value cs (b ^^ e) := by
        have w : Twist.next (Twist.toggle e) b=(b ^^ e) := by cases b <;> cases e <;> rfl
        rw [value,List.map_cons,effect,Twist.final,w];rfl
      dsimp only [Observed,play]
      rw [p.eq,a]
      exact ⟨⟨q,f,p.silent,v⟩,k⟩

def rowOf (cs : List Slot) (g : Command) :=
  (Twist.install (code cs).length g).row (Twist.bits (code cs))

theorem runCopies (cs : List Slot) (g : Command) :
    let r := Twist.rest cs.length
    let s := rowOf cs g
    let z := run s 56
    (∀ i<56,¬alarm.fires (run s i)) ∧ Observed r cs false z ∧
    Result (play r cs z) (Twist.next g (value cs false)) (Twist.duration r+6) := by
  obtain ⟨x,v,h⟩ := origin (code cs) g
  have w : (code cs).length=cs.length := List.length_map _
  rw [w] at h
  obtain ⟨q,z⟩ := h.execute
  dsimp only [rowOf]
  rw [Twist.wired,v.eq]
  exact ⟨v.silent,q,z.stop⟩

end Rule30.Watched.Control.Seven.Edge.Ripple
