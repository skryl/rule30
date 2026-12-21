import Rule30.BobbinLogicReturnCyclerTwinCuts

/-! At a fixed cut both controls are exactly stationary. Moving
the first control through one sweep and putting it after the last
gives an autonomous clock at the register's own entering history. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

def Carrier (s : Tape) :=
  ∃ (p : Digit) (t w : Tape), s=p::t ∧ w≠[] ∧ Sends s w (t++[p]) w

def Active (k : Nat) (s u : Tape) := act u s≠s ∧ Sends s (rep u k) s u

variable {w : Nat → Tape} {a u b s t : Tape} {k : Nat} {p q : Digit}

theorem cycle (e : Sends (p::s) a (q::t) a) :
    Sends (s++[p]) (send p a).ones (t++[q]) (send p a).ones := by
  obtain ⟨h,i⟩ := e
  rw [act,List.cons.injEq] at h
  have j : Sends s (send p a).ones t a := ⟨h.2,i⟩
  exact j.thenRun (Sends.row (show send p a=⟨q,(send p a).ones⟩ by rw [←h.1]))

theorem nonempty (e : below a (p::s)=a) (h : a≠[]) : (send p a).ones≠[] := by
  intro t
  rw [below,t,(Sends.empty _).2] at e
  exact h e.symm

theorem wrap (a0 : a++b≠[]) (x : below a (p::s)=a)
    (y : Sends (act a (p::s)) b (s++[p]) b) : Carrier (act a (p::s)) := by
  let q := (send p a).write
  let t := act (send p a).ones s
  have k : Sends (p::s) a (q::t) a := ⟨rfl,x⟩
  refine ⟨q,t,b++(send p a).ones,rfl,?_,y.join (cycle k)⟩
  intro h
  obtain ⟨u,v⟩ := List.append_eq_nil_iff.mp h
  rw [u,List.append_nil] at a0
  exact nonempty x a0 v

theorem Carrier.next (c : Carrier (p::s)) : Carrier (s++[p]) := by
  obtain ⟨q,t,v,h,b,g⟩ := c
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  cases s with
  | nil => exact ⟨p,[],v,rfl,b,g⟩
  | cons i s =>
    exact ⟨i,s++[p],_,rfl,nonempty g.2 b,cycle (t:=s++[p]) g⟩

theorem isolate (a0 : Places w a u b) (r : ∀n,act (w (k*n)) (p::s)=s++[p])
    (e : ∀n,below (w (k*n)) (p::s)=w n)
    (j : act (w 1) (p::s)≠s++[p]) (d : w 0≠[]) :
    ∃c v z : Tape, Places w c v z ∧ below c (p::s)=c ∧
      Active k (act c (p::s)) v ∧ Carrier (act c (p::s)) := by
  obtain ⟨c,v,z,h,l⟩ := fixed a0 r e
  obtain ⟨x,y,t⟩ := (h.next r e).unique h l
  have q := r 0
  rw [Nat.mul_zero,h.base,Action.append] at q
  rw [h.base] at d
  refine ⟨c,v,z,h,x,⟨?_,h.quiet r,y⟩,wrap d x ⟨q,t⟩⟩
  intro k
  apply j
  rw [h 1,rep,rep,List.append_nil,Action.append,Action.append,k,q]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Cut
