import Rule30.TrackChimeSievePath

/-! Every run of the event-driven observer is total, deterministic
and faithful to tape exhaustion. -/
namespace Rule30.TrackChime.Sieve
open HiddenTile.Ivy.Fifo (Word line takeOne cursor)
set_option Elab.async false
set_option maxHeartbeats 60000

variable (p : CTS.Program) (w : Word)

theorem available {i n u : Nat} (h : Ready p w i n u) :
    ∃n' u',Step p w (cursor p i) n u (line p w i).head? n' u' ∧ Ready p w (i+1) n' u' := by
  obtain ⟨r,g⟩ := h
  subst n
  let q := Cone.half p w i
  let n := Ray.launchAt p w Drum.once i
  let a := p.rules (cursor p i)
  let b := (line p w i).head?
  let m := n+18*q+(Drum.work b+1)*q+(if b=none then 2*q else 0)
  let v := 8^(append a b).length*u
  have l : Count (stream p w (duration p w i)) n (count b) m := (delay p w i _).mpr rfl
  obtain ⟨k,f,z⟩ := exponent p w Drum.once i
  have s : (lamp p w n (duration p w i)).expired=true :=
    (expired (unit p w) f z).mpr rfl
  have d : output p w n (duration p w i)=b := ((report p w Drum.once i _).mp s).2
  have y := Drum.upcoming p w i
  simp only [HiddenTile.Ivy.Fifo.table] at y
  have t : pad (append a b) u m=(v,Ray.launchAt p w Drum.once (i+1)) := by
    rw [padded,y]
    unfold v m a b q n
    cases e : line p w i with
    | nil =>
      simp [append,Drum.send,Drum.tail,Drum.value,Rotor.Front.Pair.Compass.Queue.body,Bool.toNat]
    | cons x xs =>
      rw [g (by simp [e]),e]
      cases x <;> simp [append,Drum.send]
  refine ⟨Ray.launchAt p w Drum.once (i+1),v,⟨duration p w i,m,s,d,l,t⟩,rfl,?_⟩
  intro f
  have e : line p w i≠[] := by
    intro j
    rw [HiddenTile.Ivy.Fifo.tick,j] at f
    exact f rfl
  unfold v b a
  rw [g e,HiddenTile.Ivy.Fifo.tick,Drum.scaling,Drum.size]
  cases r : line p w i with
  | nil => exact (e r).elim
  | cons x xs => cases x <;> simp [HiddenTile.Ivy.Fifo.table,append,Drum.send]

inductive Visit : Nat → Fin p.size → Nat → Nat → Prop where
  | start : Visit 0 (cursor p 0) (Drum.arrival (Cone.half p w 0) w) (Drum.tail (Cone.half p w 0) w)
  | next {i k n u b n' u'} :
      Visit i k n u → Step p w k n u b n' u' → Visit (i+1) (Drum.rotate p k) n' u'

theorem valid {i k n u} (h : Visit p w i k n u) : k=cursor p i ∧ Ready p w i n u := by
  induction h with
  | start => exact ⟨rfl,initial p w⟩
  | next e g ih =>
    obtain ⟨r,f⟩ := ih
    subst_vars
    obtain ⟨_,_,a,b⟩ := available p w f
    have v := Step.unique p w _ g a
    rw [v.2.1,v.2.2]
    exact ⟨Drum.turns _ _,b⟩

theorem arrives (i : Nat) : ∃k n u,Visit p w i k n u := by
  induction i with
  | zero => exact ⟨_,_,_,.start⟩
  | succ i ih =>
    obtain ⟨k,n,u,h⟩ := ih
    obtain ⟨r,f⟩ := valid p w h
    subst k
    obtain ⟨_,_,a,_⟩ := available p w f
    exact ⟨_,_,_,.next h a⟩

def reports (i : Nat) (b : Option Bool) :=
  ∃k n u n' u',Visit p w i k n u ∧ Step p w k n u b n' u'

theorem reads (i : Nat) (b : Option Bool) : reports p w i b ↔ b=(line p w i).head? := by
  constructor
  · rintro ⟨k,n,u,n',u',v,t⟩
    obtain ⟨r,f⟩ := valid p w v
    subst k
    obtain ⟨_,_,a,_⟩ := available p w f
    exact (Step.unique p w _ t a).1
  rintro rfl
  obtain ⟨k,n,u,h⟩ := arrives p w i
  obtain ⟨r,f⟩ := valid p w h
  subst k
  obtain ⟨_,_,a,_⟩ := available p w f
  exact ⟨_,_,_,_,_,h,a⟩

theorem detected (i : Nat) : reports p w i none ↔ line p w i=[] := by
  rw [reads]
  cases line p w i <;> simp

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem oneDelay :
    (∃i,reports Penta.Fixed.source (Penta.Fixed.input q s) i none) ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun j => detected Penta.Fixed.source (Penta.Fixed.input q s) j

end Rule30.TrackChime.Sieve
