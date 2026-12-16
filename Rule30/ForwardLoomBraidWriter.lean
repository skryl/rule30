import Rule30.ForwardLoomBraidSignal

/-! Arbitrary further raw frames. A populated, unmarked frame after
reentry writes 0001 and places it behind the unread part of the train. -/
namespace Rule30.ForwardLoom.Braid.Bridge
open Seam Watched.Control

def dateAt (u : Word) := 60+20*u.length

variable {f : Key} {a b q : Bool} {u : Word} {n : Nat}
variable (h : Rejoin.Trail (evaluate f a b) u q n)
include h

theorem near : ∃x,Holds x (!q) ∧ ∀v,
    run (seed f a b (u++v)) (dateAt u)=machine v x := by
  have g := target f a b false
  rw [result,Bool.xor_false] at g
  obtain ⟨x,e,r⟩ := h.resume g
  exact ⟨x,e,fun v => by rw [dateAt,run_add,(handoff _ _ _ _).eq];exact (r v).eq⟩

theorem visit (v : Word) :
    let X := run (seed f a b (u++v)) (dateAt u+4)
    X 0=arg v ∧ X 1=false ∧ X 2=q ∧
      Seam.optional X=issued (Seam.after (Rejoin.source (evaluate f a b) (u++v))
        (4*(63+u.length))) ∧ run X 1 1=(arg v ^^ q) := by
  obtain ⟨x,e,r⟩ := near h
  obtain ⟨y,g,t⟩ := lock v x q e
  rw [behind] at t
  dsimp only
  rw [run_add,r,t.eq,Rejoin.source,Rejoin.raw,←List.append_assoc,
    show 4*(63+u.length)=4*(Rejoin.lead (evaluate f a b)++u).length by
      rw [List.length_append,Rejoin.length],raw_issue]
  exact meets g (stay v) (arg v)

theorem writes (e : q=true) (v : Word) :
    let s := Rejoin.source (evaluate f a b) (u++true::v)
    let t := Rejoin.tagTime (evaluate f a b) u (true::v) n
    let X := run (seed f a b (u++true::v)) (dateAt u+20)
    returned X=Seam.loop ∧ returned X=issued (Seam.after s (t+1)) ∧
      Seam.after s (t+4)=entry true v (n+1) := by
  subst q
  obtain ⟨x,g,r⟩ := near h
  obtain ⟨y,d,k⟩ := lock (true::v) x true g
  obtain ⟨z,_,_,c,m⟩ := enabled (script v) d (sensor v)
  have o := (h.generated v).2.2.2
  dsimp only
  rw [o,combine,(h.arrive _).1,run_add,r,show (20:Nat)=4+16 from rfl,
    run_add,k.eq,restBits,c.eq,m]
  exact ⟨rfl,rfl,(occupied v n).same⟩

omit h

theorem series (f : Key) (a b : Bool) (d n : Nat) :
    let x := seed f a b (Rejoin.series d n)
    (evaluate f a b=true → firstGap x (80+40*d)) ∧
    (evaluate f a b=false → ¬doubleLow x ∧ ∀j,beat x j=true) := by
  have g := Rejoin.named (evaluate f a b) d n
  constructor
  · intro e
    rw [if_pos e] at g
    rw [show 80+40*d=60+date (2*d) by unfold date shift;omega]
    exact (loud _ _ _ _ g).1
  intro e
  rw [if_neg (by simp [e])] at g
  exact quiet _ _ _ _ g

set_option maxHeartbeats 10000000 in
theorem liveGate (f : Key) (a b : Bool) (w : Word) :
    Shelf.Slot (seed f a b w) 23 ⟨f,a,b,extra f⟩ := by
  have h : ∀g : Key,∀x y : Bool,∀k : Fin 31,
      (record g x y).testBit k.val=
        (Shelf.Record.mk g x y (extra g)).image (↑k.val-22) := by decide +kernel
  apply Shelf.Slot.load
  intro j l z
  obtain ⟨k,rfl⟩ : ∃k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
  rw [seed,right,show (1+↑k:Int)-23=↑k-22 by omega]
  exact h f a b ⟨k,by omega⟩

end Rule30.ForwardLoom.Braid.Bridge
