import Rule30.WatchHeadCanalMeterThirteenTwoCheck

/-! Each frame covers a 19-cell prefix. A new and unconstrained
twentieth bit may enter at every step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
open Packet

def At (x : Row) (t : Nat) (p : Data) :=
  Lower x 0 (11+t) ∧ ∃z∈frame t p,Has x 1 19 z

variable {x : Row} {t : Nat} {p : Data}

theorem mounted (p : Data) : Start (source p) p :=
  ⟨lower _ _ _,fun i _ => (upper 0 11 (word p) i).symm⟩

theorem Start.begin (a : Start x p) : At x 0 p :=
  ⟨a.1,_,(startCheck p).1,a.2⟩

theorem Start.accepted (a : Start x p) : Admitted x := by
  refine ⟨a.1,.inr ⟨22,by decide,?_⟩⟩
  have q : word p%2^5=22 := (startCheck p).2.1
  intro i l
  rw [←q,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact a.2 _ (by omega)

theorem Start.received (a : Start x p) : input x=p := by
  have h : (word p).testBit 5=x 6 := a.2 5 (by decide)
  have r : (word p).testBit 9=x 10 := a.2 9 (by decide)
  rw [input,←h,←r]
  exact (startCheck p).2.2

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

theorem At.advance (a : At x t p) (l : t<stop p) :
    ¬hit x 0 ∧ At (Rule30.step x) (t+1) p := by
  obtain ⟨h,z,m,r⟩ := a
  obtain ⟨j,k⟩ := walkCheck p ⟨t,l⟩ z m
  have d : ¬hit x 0 := by
    rintro ⟨s,v⟩
    have n : z.testBit 0=x 1 := r 0 (by decide)
    rw [h.current] at s
    rcases j with u|u
    · exact Bool.false_ne_true (s.symm.trans u)
    exact Bool.false_ne_true (u.symm.trans (n.trans v))
  refine ⟨d,h.next d,_,k (x 20),?_⟩
  have c := literal x 0
  rw [h.current] at c
  have u := (c.append (r.append (literal x _))).after (m:=19) 1 (by decide)
  intro i hi
  rw [image,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact u _ hi

theorem At.first (a : At x 1 p) : Two.first x=p := by
  obtain ⟨_,z,m,r⟩ := a
  have h : z.testBit 6=x 7 := r 6 (by decide)
  have u : z.testBit 8=x 9 := r 8 (by decide)
  rw [Two.first,←h,←u]
  exact (firstCheck p p z m).1

theorem At.written (a : At x 2 p) : Two.written x=p := by
  obtain ⟨_,z,m,r⟩ := a
  have h : z.testBit 5=x 6 := r 5 (by decide)
  have u : z.testBit 9=x 10 := r 9 (by decide)
  rw [Two.written,←h,←u]
  exact (writesCheck p p z m).1

theorem At.mark (a : At x 8 p) : Two.mark x=positive p := by
  obtain ⟨_,z,m,r⟩ := a
  have h : z.testBit 5=x 6 := r 5 (by decide)
  rw [Two.mark,←h]
  exact markCheck p z m

theorem At.release (a : At x 13 (true,true)) : Fire x := by
  obtain ⟨h,z,m,r⟩ := a
  exact ⟨h.phase (by decide),(r 0 (by decide)).symm.trans (sendCheck z m)⟩

theorem At.lock (a : At x (stop p) p) (h : positive p=false) :
    Locked x 0 (11+stop p) := by
  obtain ⟨j,z,m,r⟩ := a
  refine ⟨j,_,silentCheck p h z m,?_⟩
  intro i l
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact r _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Two
