import Rule30.ForwardLoomBobbinDrift

/-! Move an erasing suffix to the head. Replacing it there by any
one-sweep preimage compensates for the changed cut. After one extra
ordinary sweep both high-position states are exactly equal. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase
open Drift (Sends)
open Action (act below)
set_option Elab.async false

variable {r p q : Digit} {c a t v s x y : Tape}

theorem move (h : send r c=⟨p,t⟩)
    (g : p::act (a++t) s=s++[q]) (e : below t (act a s)=[]) (f : below a s=v) :
    turns ⟨r,c++a⟩ (s.length+1)=turn ⟨q,v⟩ := by
  induction s generalizing r p c a t with
  | nil =>
    change [p]=[q] at g
    change t=[] at e
    change a=v at f
    subst t
    change send r (c++a)=send q v
    rw [send.append,h,(List.cons.inj g).1,f]
    rfl
  | cons i s ih =>
    rw [List.cons_append,List.cons.injEq] at g
    obtain ⟨rfl,g⟩ := g
    rw [act,send.append,pre] at g
    rw [act,below] at e
    rw [below] at f
    have first : turns ⟨r,c++a⟩ 1=⟨(send p a).write,t++(send p a).ones⟩ := by
      change send r (c++a)=_
      rw [send.append,h]
      rfl
    rw [List.length_cons,Nat.add_comm (s.length+1) 1,turns.add,first]
    exact ih rfl g e f

theorem shift (h : send r c=⟨p,t⟩) (d : Sends s a x v)
    (u : Sends x t y []) (z : p::y=s++[q]) (k : Nat) :
    turns ⟨r,c++a⟩ (s.length+1+k)=turns ⟨q,v⟩ (1+k) := by
  have m := move (s:=s) (a:=a) (q:=q) h
    (by rw [Action.append,d.1,u.1,z]) (by rw [d.1,u.2]) d.2
  rw [turns.add,m,turns.add]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase
