import Rule30.WatchHeadCanalMeterThirteenLinkAudit

/-! A computed local frame covers each tick through the lock.
The region outside the frame may supply arbitrary eastern data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Packet

def At (x : Row) (d : Int) (q : Case) (t : Nat) :=
  Lower x d (11+t) ∧ ∃z∈frame q t,Has x (d+1) 19 z

variable {x : Row} {q : Case} {d : Int} {t z : Nat} {v : Bool}

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private theorem adjust (l : Lower x d (11+t+1)) (p : Has x (d+1) 19 (Two.image t z v)) :
    Lower (flip q d (t+1) x) d (11+t+1) ∧
      Has (flip q d (t+1) x) (d+1) 19 (image q t z v) := by
  rw [flip,image]
  by_cases a : (address q).1=t+1
  · have g : ∀j : Case,0<(address j).1 → 0<(address j).2 := by decide +kernel
    have b := g q (by omega)
    rw [if_pos a,if_pos a]
    refine ⟨?_,?_⟩
    · intro i;rw [trial,if_neg (by omega),l]
    intro i u
    rw [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,p i u,trial]
    split
    · rename_i e
      rw [e,decide_eq_true (by omega),Bool.xor_true]
    rw [decide_eq_false (by omega),Bool.xor_false]
  rw [if_neg a,if_neg a]
  exact ⟨l,p⟩

theorem At.advance (p : At x d q t) (u : t<11) :
    ¬hit x d ∧ At (flip q d (t+1) (Rule30.step x)) d q (t+1) := by
  obtain ⟨h,z,m,r⟩ := p
  obtain ⟨j,k⟩ := audit q ⟨t,u⟩ z m
  have low : ¬hit x d := by
    rintro ⟨s,w⟩
    have n : z.testBit 0=x (d+1) := by simpa using r 0 (by decide)
    rw [h.current] at s
    rcases j with a|a
    · exact Bool.false_ne_true (s.symm.trans a)
    exact Bool.false_ne_true (a.symm.trans (n.trans w))
  have c := literal x d
  rw [h.current] at c
  have b := (c.append (r.append (literal x _))).after (m:=19) 1 (by decide)
  have a : Has (Rule30.step x) (d+1) 19 (Two.image t z (x (d+1+19))) := by
    intro i l
    rw [Two.image,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    exact b i l
  obtain ⟨e,f⟩ := adjust (q:=q) (h.next low) a
  exact ⟨low,e,_,k _,f⟩

theorem tracking (h : Start x d (data q)) (u : t≤11) : At (history q x d t) d q t := by
  induction t with
  | zero => exact ⟨h.1,_,List.mem_singleton.mpr rfl,h.2⟩
  | succ i ih => exact ((ih (by omega)).advance u).2

theorem locked (h : Start x d (data q)) (a : q.val≠3) (u : 11≤t) :
    Locked (history q x d t) d (11+t) := by
  have bound : ∀i : Case,(address i).1≤8 := by decide +kernel
  have lock : Locked (history q x d 11) d (11+11) := by
    obtain ⟨l,z,r,s⟩ := tracking h (t:=11) (by decide)
    refine ⟨l,_,lockAudit q a z r,?_⟩
    intro i k
    rw [show 2048=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true k,Bool.true_and]
    exact s _ (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  clear u
  induction k with
  | zero => exact lock
  | succ k ih =>
    rw [show 11+(k+1)=11+k+1 by omega,history,flip,if_neg (by have := bound q;omega)]
    exact ih.step.2

theorem stays (h : Start x d (data q)) (a : q.val≠3) (t : Nat) :
    Lower (history q x d t) d (11+t) ∧ ¬hit (history q x d t) d := by
  by_cases u : t<11
  · have g := tracking h (Nat.le_of_lt u)
    exact ⟨g.1,(g.advance u).1⟩
  have g := locked h a (Nat.le_of_not_lt u)
  exact ⟨g.1,g.step.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
