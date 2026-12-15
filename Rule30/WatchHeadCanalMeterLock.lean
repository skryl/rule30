import Rule30.WatchHeadCanalMeterLoop

/-! Restoring the high operand at the incoming contact locks
the receiver into the ordinary two-command loop forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

def Arrival (x : Row) := Lower x 0 12 ∧ Has x 1 11 0x523
def Shield (x : Row) := Lower x 0 12 ∧ Has x 1 11 0x533
def restore (y : Nat → Row) (j : Nat) :=
  splice y (26*j) (trial (y (26*j)) 5 true)

variable {x : Row} {y : Nat → Row} {t j : Nat}

theorem Arrival.ready (a : Arrival x) : Ready x false := by
  refine ⟨a.1,fun i l => ?_⟩
  rw [←a.2 i (by omega),show frame false=0x523%2^7 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem Arrival.shield (a : Arrival x) : Shield (trial x 5 true) := by
  have p : ∀i : Fin 11,(0x533:Nat).testBit i.val=
      if i.val=4 then true else (0x523:Nat).testBit i.val := by decide +kernel
  refine ⟨(a.ready.set true).1,fun i l => ?_⟩
  simp only [trial,show (1:Int)+↑i=5 ↔ i=4 by omega,←a.2 i l]
  exact p ⟨i,l⟩

private def entrance : Stage := ⟨5,19,[41]⟩
private def exit : Stage := ⟨5,28,[46]⟩

private theorem lock (h : Shield x) : Locked (run x 1) 0 13 := by
  have q : entrance.holds x 0 := ⟨41,by decide,h.2⟩
  have c : entrance.valid exit 12=true := by decide +kernel
  obtain ⟨_,l,v,e,d⟩ := Stage.advance h.1 q c
  have a : v=46 := by simpa [exit] using e
  subst v
  exact ⟨l,0x5dc,by decide,d⟩

private theorem kept (h : Shield x) (i : Nat) :
    Locked (run x (i+1)) 0 (12+(i+1)) := by
  induction i with
  | zero => exact lock h
  | succ i ih =>
    rw [show 12+(i+1+1)=12+(i+1)+1 by omega]
    exact ih.step.2

theorem Shield.stays (h : Shield x) (i : Nat) :
    Lower (run x i) 0 (12+i) := by
  cases i
  · exact h.1
  exact (kept h _).1

theorem Shield.open (h : Shield x) (i : Nat) : operand (run x (26*i))=true := by
  have p : ∀z∈safe 12,z.testBit 4=true := by decide +kernel
  by_cases a : 26*i=0
  · rw [a];exact (h.2 4 (by decide)).symm.trans (by decide)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero a
  obtain ⟨_,z,v,m⟩ := kept h k
  rw [show (12+(k+1))%13=12 by omega] at v
  rw [e]
  exact (m 4 (by decide)).symm.trans (p z v)

theorem cancel (a : Arrival (y (26*j))) (q : ∀i<26*j,Intact y i)
    (r : ∀i<j,operand (y (26*i))=true) : Active (restore y j) := by
  apply active
  · intro i
    by_cases p : i<26*j
    · rw [Intact,restore,splice.left p];exact q _ p
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    rw [Intact,restore,splice.right]
    exact (a.shield.stays k).phase (by omega)
  intro i
  by_cases p : i<j
  · rw [restore,splice.left (by omega)]
    exact r _ p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  rw [Nat.mul_add,restore,splice.right]
  exact a.shield.open _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
