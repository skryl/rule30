import Rule30.WatchHeadCanalMeterThirteenSplitCheck

/-! Track sites −2 through +16. The only external bits needed to
advance this window are the proved rhythm at −3 and a free +17. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Packet
open Two (Data)

def Seen (x : Row) (p : Data) (t : Nat) := ∃z∈frame p t,Has x (-2) 19 z

variable {x : Row} {p q : Data} {t z : Nat}

theorem Start.initial (a : Start x p) : Seen x p 0 := by
  have l : Has x (-2) 3 2 := by
    intro i r
    have g : ∀j : Fin 3,(2:Nat).testBit j.val=ground 11 (2-j.val) := by decide
    rw [show (-2:Int)+↑i=0-↑(2-i:Nat) by omega,a.1]
    exact g ⟨_,r⟩
  refine ⟨_,(initialCheck p).1,?_⟩
  have g : 2+8*seed p=Plan.Packed.join 1 3 2 (seed p) := by
    rcases p with ⟨u,v⟩;cases u <;> cases v <;> decide
  rw [g];exact l.append a.2

theorem Start.received (a : Start x p) : loaded x=p := by
  have h : (seed p).testBit 11=x 12 := a.2 11 (by decide)
  have g : (seed p).testBit 7=x 8 := a.2 7 (by decide)
  rw [loaded,←h,←g]
  exact (initialCheck p).2

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

theorem raw (h : x (-3)=beat 3 t) (r : Has x (-2) 19 z) :
    Has (Rule30.step x) (-2) 19 (image t z (x 17)) := by
  have b := literal x (-3)
  rw [h] at b
  have g := (b.append (r.append (literal x _))).after (m:=19) 1 (by decide)
  intro i l
  rw [image,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact g i l

theorem Seen.written (a : Seen x p 3) (h : x (-3)=beat 3 3) :
    Split.written (Rule30.step x)=p := by
  obtain ⟨z,e,r⟩ := a
  have u := raw h r
  have c : (image 3 z (x 17)).testBit 10=Rule30.step x 8 := u 10 (by decide)
  have d : (image 3 z (x 17)).testBit 8=Rule30.step x 6 := u 8 (by decide)
  rw [Split.written,←c,←d]
  exact (swapped p p z e _).1

theorem Seen.dark (a : Seen x p t) (l : t<edge p) : ¬hit x 0 := by
  obtain ⟨z,e,r⟩ := a
  rintro ⟨i,j⟩
  have h : z.testBit 2=x 0 := r 2 (by decide)
  have g : z.testBit 3=x 1 := r 3 (by decide)
  rcases Split.dark p ⟨_,l⟩ z e with b|b
  · exact Bool.false_ne_true (i.symm.trans (h.symm.trans b))
  exact Bool.false_ne_true (b.symm.trans (g.trans j))

theorem Seen.advance (a : Seen x p t) (q : Data) (h : x (-3)=beat 3 t)
    (l : t<21) (s : t<20 ∨ edge p=21) :
    Seen (update x q t) (if t=3 then q else p) (t+1) := by
  obtain ⟨z,e,r⟩ := a
  have u := raw h r
  by_cases m : t=3
  · subst t
    obtain ⟨_,v,g⟩ := swapped p q z e (x 17)
    rw [update,if_pos rfl,if_pos rfl]
    refine ⟨_,v,?_⟩
    intro i w
    simp only [assign,trial,show (-2:Int)+↑i=6 ↔ i=8 by omega,
      show (-2:Int)+↑i=8 ↔ i=10 by omega,←u i w]
    exact g ⟨_,w⟩
  rw [update,if_neg m,if_neg m]
  exact ⟨_,forward p ⟨t,l⟩ m z e s _,u⟩

theorem advance (h : Lower x 0 (11+t)) (v : ¬hit x 0) :
    Lower (update x q t) 0 (11+(t+1)) := by
  rw [update,←Nat.add_assoc]
  split
  · intro i
    rw [assign,trial,if_neg (by omega),trial,if_neg (by omega)]
    exact h.next v i
  exact h.next v

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
