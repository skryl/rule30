import Rule30.ForwardLoomBobbinLocalSettle

/-! A finite test of the incoming phase condition suffices. After
the original cut settles, the third and fourth subsequent carrier
periods give the same entire FIFO. The source then repeats forever. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
set_option Elab.async false

variable {s w x y z : Tape} {p : Digit}

theorem insert (y : Tape) (h : Held (act x s) z) :
    act (x++z++y) s=act (x++y) s ∧
    below (x++z++y) s=below x s++below z (act x s)++below y (act x s) := by
  simp [Action.append,below.product,h.results.2.2]

theorem stayed (e : below x s=x) (n : Nat) :
    below x (rep s n)=x ∧ act x (rep s n)=rep (act x s) n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rep.back,rep.back _ n,below.append,Action.extend,ih.1,ih.2,e]
    exact ⟨rfl,rfl⟩

theorem mounted (e : x++y=w) (c : Carrier s w) (f : below x s=x)
    (h : Held (act x (rep s 4)) z) :
    below (x++z++y) (rep s 4)=below (x++z++y) (rep s 3) := by
  have l : x <+: w := ⟨y,e⟩
  have a := c.fixed x l f
  have g : below y (act x s)=y := by
    have k := c.home
    rw [←e,below.product,f] at k
    exact List.append_cancel_left k
  have d : Held (act x (rep s 3)) z := by
    have k := h
    rw [rep.back,Action.extend] at k
    exact (Held.join k).1
  rw [(insert y h).2,(insert y d).2,
    (stayed f 4).1,(stayed f 3).1,(stayed f 4).2,(stayed f 3).2,
    (stayed g 4).1,(stayed g 3).1]
  rw [(stayed f 4).2] at h
  rw [repeats a h]

theorem sameWord (e : x++y=w) (c : Carrier s w) (k : Nat)
    (f : below (below x (rep s k)) s=below x (rep s k))
    (h : Held (act x (rep s (k+4))) z) :
    below (x++z++y) (rep s (k+4))=below (x++z++y) (rep s (k+3)) := by
  have u : below x (rep s k)++below y (act x (rep s k))=w := by
    rw [←below.product,e,c.back]
  rw [rep.add,Action.extend] at h
  obtain ⟨a,b⟩ := Held.join h
  rw [rep.add,rep.add s k 3,below.append,below.append _ _ (rep s 3),(insert y a).2]
  exact mounted u c f b

theorem Carrier.closes (c : Carrier s w) (e : p::act w s=s++[p]) (n : Nat) :
    p::act w (rep s n)=rep s n++[p] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep.back,Action.extend,c.back,←List.cons_append,ih,List.append_assoc,
      List.append_assoc,←e]
    rfl

theorem Carrier.run (c : Carrier s w) (a : p::act w s=s++[p]) (e : x++y=w)
    (n : Nat) (h : Held (act x (rep s n)) z) :
    turns ⟨p,x++z++y⟩ (s.length*n)=⟨p,below (x++z++y) (rep s n)⟩ := by
  have l (i : Nat) : (rep s i).length=s.length*i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [rep.back,List.length_append,ih,Nat.mul_succ]
  rw [←l]
  apply Scale.closes
  rw [(insert y h).1,e,c.closes a]

theorem returns (e : x++y=w) (c : Carrier s w) (a : p::act w s=s++[p]) (k : Nat)
    (f : below (below x (rep s k)) s=below x (rep s k))
    (h : Held (act x (rep s (k+4))) z) :
    turns ⟨p,x++z++y⟩ (s.length*(k+4))=
    turns ⟨p,x++z++y⟩ (s.length*(k+3)) := by
  have g := h
  rw [rep.back,Action.extend] at g
  rw [c.run a e _ h,c.run a e _ (Held.join g).1,sameWord e c k f h]

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
