import Rule30.ForwardLoomBobbinFifo

/-! A partial FIFO sweep can move the beginning of the queue
between two stored populations. The witness is an actual later
binary command time on the original source word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open HiddenTile.Ivy.Fifo (Word line tick)
set_option Elab.async false

private theorem locate (p : Digit) (w : Word) (u v : Tape)
    (h : (scan p w).ones=u++v) :
    ∃x y, w=x++y ∧ (scan p x).ones=u := by
  induction w generalizing p u with
  | nil =>
    change []=u++v at h
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨[],[],rfl,rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨x,y,e,hx⟩ := ih (p+1) u h
      exact ⟨false::x,y,by rw [List.cons_append,e],hx⟩
    | true =>
      cases u with
      | nil => exact ⟨[],true::w,rfl,rfl⟩
      | cons z u =>
        change p::(scan (p+1) w).ones=z::(u++v) at h
        obtain ⟨rfl,k⟩ := List.cons.inj h
        obtain ⟨x,y,e,hx⟩ := ih (p+1) u k
        exact ⟨true::x,y,by rw [List.cons_append,e],congrArg (List.cons p) hx⟩

variable {w : Word} {t : Nat} {p q : Digit} {u v z : Tape}

theorem portion (h : read w t=⟨p,u++v⟩) (e : send p u=⟨q,z⟩) :
    ∃s, t≤s ∧ read w s=⟨q,v++z⟩ := by
  obtain ⟨x,y,atTime,hx⟩ := locate (phase t) (line source w t) u v (congrArg State.ones h)
  rw [read,atTime,scan.append,hx,scan.write] at h
  have hy : scan (phase (t+x.length)) y=⟨p,v⟩ := by
    cases a : scan (phase (t+x.length)) y with
    | mk k r =>
      rw [a,pre] at h
      obtain ⟨rfl,eq⟩ := State.mk.inj h
      change u++r=u++v at eq
      rw [List.append_cancel_left eq]
  refine ⟨t+x.length,Nat.le_add_right _ _,?_⟩
  rw [read,sweep atTime,hx,scan.append,hy]
  change pre v (send p u)=_
  rw [e]
  rfl

theorem turnsAt {a : State} (h : read w t=a) (k : Nat) :
    ∃s, t≤s ∧ read w s=turns a k := by
  induction k with
  | zero => exact ⟨t,Nat.le_refl _,h⟩
  | succ k ih =>
    obtain ⟨s,e,g⟩ := ih
    refine ⟨s+(line source w s).length,Nat.le_trans e (Nat.le_add_right _ _),?_⟩
    rw [generation,g,turns]

theorem strict {a : State} (h : read w t=a) (l : a.ones≠[]) {k : Nat} (p : 0<k) :
    ∃s, t<s ∧ read w s=turns a k := by
  cases k with
  | zero => contradiction
  | succ k =>
    have pos : 0<(line source w t).length := by
      cases q : line source w t with
      | nil =>
        rw [read,q] at h
        exact False.elim (l (congrArg State.ones h.symm))
      | cons => simp
    obtain ⟨s,hs,z⟩ := turnsAt ((generation w t).trans (congrArg turn h)) k
    rw [show k+1=1+k by omega,turns.add]
    exact ⟨s,by omega,z⟩

def Later (a b : State) :=
  ∀(w : Word) (t : Nat), read w t=a → ∃s, t<s ∧ read w s=b

theorem Later.trans {a b c : State} (x : Later a b) (y : Later b c) : Later a c := by
  intro w t h
  obtain ⟨n,e,k⟩ := x w t h
  obtain ⟨m,g,l⟩ := y w n k
  exact ⟨m,Nat.lt_trans e g,l⟩

theorem after {a : State} (l : a.ones≠[]) {k : Nat} (m : 0<k)
    (h : turns a k=⟨p,u++v⟩) (e : send p u=⟨q,z⟩) :
    Later a ⟨q,v++z⟩ := by
  intro w t hs
  obtain ⟨r,g,y⟩ := strict hs l m
  obtain ⟨s,j,f⟩ := portion (y.trans h) e
  exact ⟨s,Nat.lt_of_lt_of_le g j,f⟩

theorem empty {p : Digit} (h : read w t=⟨p,[]⟩) : ∃s,line source w s=[] :=
  ⟨_,by rw [produced,h];rfl⟩

theorem silent {s : Nat} (l : t≤s) (h : line source w t=[]) : (read w s).ones=[] := by
  have e : line source w s=[] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    clear l
    induction k with
    | zero => exact h
    | succ k ih => rw [Nat.add_succ,tick,ih];rfl
  rw [read,e]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
