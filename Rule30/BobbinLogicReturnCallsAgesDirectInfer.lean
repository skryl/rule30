import Rule30.BobbinLogicReturnCallsAgesDirectDecode

/-! Infer the phase paths between the two stacks from a candidate
middle controller. Its normalized word must be a prefix of both
branch images. The passive storage unit satisfies a related test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Drift (Sends)
open Action (act below rep)
set_option Elab.async false
set_option maxRecDepth 12000

variable {r t s u v x : Tape} {p q k : Digit}

theorem unmark (h : SendsTo s u t v) (f : send 0 v=⟨k,x⟩) :
    Sends (s++[0]) u (t++[k]) x := by
  have w : send 0 (below u s)=⟨k,x⟩ := Eq.trans h.2 f
  rw [Sends,Action.extend,Action.below.append,act,act,below,below,w,h.1]
  exact ⟨rfl,rfl⟩

theorem test (l : s.length=t.length) (m : root u=q) (f : send 0 v=⟨k,x⟩) :
    SendsTo (p::s) u ((p+q)::t) v ↔
    Sends (s++[0]) (Normal.move p (image u)) (t++[k]) x := by
  have e : send p u=⟨p+q,Normal.move p (image u)⟩ := by rw [translate,m]
  constructor
  · intro h
    have a := unmark (afterFirst h) f
    rw [e] at a
    exact a
  intro h
  have a := marker h l f
  rw [SendsTo,act,below,e]
  exact ⟨congrArg (List.cons _) a.1,a.2⟩

theorem residue (a : Nat) (q : Digit) :
    send q (Reel.ticks 2 a)=⟨q,Reel.ticks (q+1) a⟩ := by
  have g : Sends [q] [2] [q] [q+1] := (show ∀i : Digit,Sends [i] [2] [i] [i+1] by unfold Sends; decide) q
  have t := Reel.copies g a
  exact state (List.cons.inj t.1).1 t.2

theorem extend (q : Digit) (w : Tape) (a : Nat) (h : root w=q) :
    send 0 (w++Reel.ticks 2 a)=⟨q,image w++Reel.ticks (q+1) a⟩ := by
  unfold root at h
  rw [send.append,h,residue]
  rfl

theorem front (a : Nat) (l : s.length=t.length) (h : root u=q) :
    SendsTo (p::s) u ((p+q)::t) (u++Reel.ticks 2 a) ↔
    Sends (s++[0]) (Normal.move p (image u)) (t++[q])
      (image u++Reel.ticks (q+1) a) :=
  test l h (extend q u a h)

theorem stable (m : Nat) (a : root v=0) :
    send 0 (rep v m)=⟨0,rep (image v) m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold root at a
    rw [rep,send.append,a,ih,rep]
    rfl

theorem storage (m : Nat) (a : root v=0) :
    SendsTo (p::s) v (p::s) (rep v m) ↔
    Sends (s++[0]) (Normal.move p (image v)) (s++[0]) (rep (image v) m) := by
  have t := test (p:=p) (s:=s) (t:=s) rfl a (stable m a)
  rw [show p+0=p from (show ∀i : Digit,i+0=i by decide) p] at t
  exact t


theorem firstShift (h : SendsTo (p::s) u (q::t) v) : p+root u=q := by
  have c : (send p u).write=q := (List.cons.inj h.1).1
  rw [translate] at c
  exact c

theorem neutral (h : SendsTo (p::s) u (p::s) v) : root u=0 :=
  (show ∀i j : Digit, i+j=i → j=0 by decide) p _ (firstShift h)

theorem deposit (a : Nat) (l : s.length=t.length) (h : root u=q) (e : root v=0) :
    SendsTo (p::s) u ((p+q)::t) (u++rep v a) ↔
    Sends (s++[0]) (Normal.move p (image u)) (t++[q])
      (image u++Normal.move q (rep (image v) a)) := by
  have b := stable a e
  have k : send q (rep v a)=⟨q,Normal.move q (rep (image v) a)⟩ := by
    rw [translate,root,image,b]
    change State.mk (q+0) _ = _
    rw [show q+0=q from (show ∀i : Digit,i+0=i by decide) q]
  refine test l h ?_
  unfold root at h
  rw [send.append,h,k]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
