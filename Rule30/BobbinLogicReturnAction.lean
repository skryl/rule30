import Rule30.BobbinLogicReturnCycle
import Rule30.BobbinLogicEnergyOrder

/-! Arbitrary phase contexts. Two words with equal actions can replace
one another at any cut of an ordinary binary installation. Their raw
descendant words may differ. Their exhaustion outcomes agree. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
open Action (act below)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def Same (u v : Tape) := ∀s,act u s=act v s

variable {a b c d s t r : Tape}

theorem Same.refl (a : Tape) : Same a a := fun _ => rfl
theorem Same.symm (h : Same a b) : Same b a := fun i => (h i).symm
theorem Same.trans (h : Same a b) (g : Same b c) : Same a c := fun i => (h i).trans (g i)

theorem Same.join (h : Same a b) (g : Same c d) : Same (a++c) (b++d) := by
  intro i
  rw [Action.append,Action.append,h,g]

theorem Same.sectionAt (h : Same a b) (i : Tape) : Same (below a i) (below b i) := by
  intro j
  have e := h (i++j)
  rw [Action.extend,Action.extend,h] at e
  exact List.append_cancel_left e

theorem Same.vanishes (h : Same a []) : Energy.mass a=0 := by
  apply (Energy.finiteOrder a).mp
  refine ⟨1,by decide,fun i => ?_⟩
  rw [Action.rep,Action.rep,List.append_nil,h,Action.none]

theorem Same.blank (h : Same a []) (p : Digit) : (send p a).ones=[] :=
  Energy.dead h.vanishes p

def Alike (u v : State) := u.write=v.write ∧ Same u.ones v.ones

variable {u v w : State}

theorem Alike.refl (u : State) : Alike u u := ⟨rfl,Same.refl _⟩
theorem Alike.symm (h : Alike u v) : Alike v u := ⟨h.1.symm,h.2.symm⟩
theorem Alike.trans (h : Alike u v) (g : Alike v w) : Alike u w :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem Alike.future (h : Alike u v) (n : Nat) : Alike (turns u n) (turns v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [turns,turns,turn,turn,ih.1]
    have e := ih.2 [(turns v n).write]
    rw [act,act] at e
    exact ⟨(List.cons.inj e).1,ih.2.sectionAt [(turns v n).write]⟩

theorem Alike.drops (h : Alike u v) (e : drains u) : drains v := by
  obtain ⟨k,g⟩ := e
  have f := (h.future k).2.symm
  rw [g] at f
  exact ⟨k+1,f.blank _⟩

theorem Alike.iff (h : Alike u v) : drains u ↔ drains v := ⟨h.drops,h.symm.drops⟩

theorem Same.context (h : Same a b) (p : Digit) (l r : Tape) :
    (∃i,line source (Energy.literal p (l++a++r)) i=[]) ↔
      ∃i,line source (Energy.literal p (l++b++r)) i=[] := by
  rw [Fifo.halt,Fifo.halt,Energy.install,Energy.install]
  exact Alike.iff ⟨rfl,((Same.refl l).join h).join (Same.refl r)⟩

/-- Agreement at the selected entering history followed by any tail. -/
def Leads (s a t b : Tape) := act a s=t ∧ Same (below a s) b

theorem Leads.characterize : Leads s a t b ↔ ∀r,act a (s++r)=t++act b r := by
  constructor
  · rintro ⟨h,g⟩ r
    rw [Action.extend,h,g]
  intro h
  have e : act a s=t := by simpa [act] using h []
  refine ⟨e,?_⟩
  intro r
  have f := h r
  rw [Action.extend,e] at f
  exact List.append_cancel_left f

theorem Leads.exact (h : Drift.Sends s a t b) : Leads s a t b :=
  ⟨h.1,by rw [h.2]; exact Same.refl _⟩

theorem Leads.join (h : Leads s a t b) (g : Leads t c r d) :
    Leads s (a++c) r (b++d) := by
  rw [Leads,Action.append,Action.below.product,h.1,g.1]
  exact ⟨rfl,h.2.join g.2⟩

theorem Leads.result {p q : Digit} (h : Leads s a t b)
    (e : p::t=s++[q]) : Alike (turns ⟨p,a⟩ s.length) ⟨q,b⟩ := by
  rw [Scale.closes (a:=a) (by rw [h.1]; exact e : p::act a s=s++[q])]
  exact ⟨rfl,h.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack
