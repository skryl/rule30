import Rule30.BobbinLogicReturnWingsRackFits
import Rule30.ForwardLoomBobbinSuffixInput

/-! A sufficient condition for a single unbounded source orbit.
The branch equations use the final gap words only. The family may
depend on the command date, current width and previous branch choices.
Constructing a recurrent family remains open. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
open HiddenTile.Ivy.Fifo (Word line table takeOne)
set_option Elab.async false

def input (g : Code) (w : Word) := Energy.literal 1 (deck g (fresh w)).ones

def width (n : Nat) (w : Word) (b : Bool) := n+(add w b).length

def Orbit (p : CTS.Program) (R : Nat → Nat → Code → Prop) :=
  ∀t n g,R t (n+1) g → ∃f,
    Fits initial f (add (table p t)) g n ∧ ∀b,R (t+1) (width n (table p t) b) (f b)

theorem sizes (w : Word) (b : Bool) (xs : Data) :
    (xs.map (advance b) ++ add w b).length=width xs.length w b := by
  rw [List.length_append,List.length_map,width]

theorem empty (f : Code) (xs : Data) : (deck f xs).ones=[] ↔ decode xs=[] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs =>
    change left x ++ _=[] ↔ bit x :: decode xs=[]
    simp [left,show A≠[] by decide]

variable {p : CTS.Program} {R : Nat → Nat → Code → Prop} {g : Code} {w : Word}

theorem installed (g : Code) (w : Word) : scan 0 (input g w)=deck g (fresh w) :=
  Energy.install _ _

theorem orbit (h : Orbit p R) (init : R 0 w.length g) (t : Nat) :
    ∃f xs,turns (scan 0 (input g w)) (32*t)=deck f xs ∧ valid xs ∧
      decode xs=line p w t ∧ (xs≠[] → R t xs.length f) := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,turns,installed]
    exact ⟨g,fresh w,rfl,freshValid w,restored w,fun _ => by simpa [fresh] using init⟩
  | succ t ih =>
    obtain ⟨f,xs,s,e,u,i⟩ := ih
    rw [Nat.mul_succ,turns.add,s,HiddenTile.Ivy.Fifo.tick,←u]
    cases xs with
    | nil =>
      have v (k : Nat) : turns (deck f []) k=deck f [] := by
        induction k with
        | zero => rfl
        | succ k ih => rw [turns,ih];rfl
      exact ⟨f,[],v _,e,rfl,fun j => False.elim (j rfl)⟩
    | cons x xs =>
      obtain ⟨n,a,b⟩ := h t xs.length f (i (by simp))
      refine ⟨n (bit x),step (table p t) (x::xs),transferred (headBit e) a,
        nextValid e _,decoded _ _,?_⟩
      intro _
      rw [step,sizes]
      exact b _

theorem binary (h : Orbit p R) (init : R 0 w.length g) (t : Nat) :
    let v := input g w
    ∃f xs,read v (stamp v (32*t))=deck f xs ∧ valid xs ∧ decode xs=line p w t := by
  obtain ⟨f,xs,s,e,u,_⟩ := orbit h init t
  exact ⟨f,xs,(Fifo.exact _ _).trans s,e,u⟩

theorem halt (h : Orbit p R) (init : R 0 w.length g) :
    (∃t,line source (input g w) t=[]) ↔ ∃t,line p w t=[] := by
  rw [Fifo.halt]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨f,xs,s,_,u,_⟩ := orbit h init t
    have q := Suffix.emptyTail e (31*t)
    rw [show t+31*t=32*t by omega,s,empty,u] at q
    exact ⟨t,q⟩
  rintro ⟨t,e⟩
  obtain ⟨f,xs,s,_,u,_⟩ := orbit h init t
  exact ⟨32*t,by rw [s,empty,u,e]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack.Shift
