import Rule30.DrumMirrorTern

/-! Localize the interruption exactly. On every block, 13 ticks after
the pin the Tern-aligned command field is 127234. For that field two
east continuations contradict the screen test. -/
namespace Rule30.DrumMirror.Active
open Packet Plan.Packed Recurrent
open Two.Feedback.Control.Dense (safe)
open Routing.Op (guard)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem aligned {x : Row} {b : Bool} (h : Live x b) :
    Has (frame x 1) (-16) 19 127234 := by
  have u : Rail.Tape x [352301,493586,479800] := h.first.tape
  obtain ⟨a,p⟩ := u.next shields.1
  have z : safe 493586=true := by
    have e := shields.2
    rw [List.all_cons,Bool.and_eq_true] at e
    exact e.1
  have f := (p.next z).1
  have t := (a.append h.first.data).after (m:=3) 13 (by decide)
  have r : Has (frame x 1) 0 3 1 := by
    have eq : ∀ c : Bool, agree 3 (evolve (raw c) 13) 1=true := by decide +kernel
    have v := t.replace (Nat.le_refl _) (eq b)
    intro i l
    rw [v _ l,frame]
    congr 1
    omega
  have d := f.append r
  have c : ∀ i : Fin 19, (join 1 19 493586 1).testBit (3+i.val)=(127234:Nat).testBit i.val :=
    by decide +kernel
  intro i l
  rw [← c ⟨i,l⟩,d _ (by change 3+i<19+3;omega)]
  congr 1
  change (-19:Int)+↑(3+i:Nat)= -16+↑i
  omega

theorem field (b : Bool) (tail : Row) (k : Nat) :
    Has (frame (row b tail) (3*k+1)) (-19) 19 127234 := by
  intro i hi
  have e := aligned (every b tail k) i hi
  rw [frame,after] at e
  rw [e,frame]
  congr 1 <;> omega

def observation (q v : Nat) :=
  evolve (join 1 1 0 (join 1 19 q v)) 10 &&& ones 7

theorem difference : observation 127234 0 ≠ observation 127234 1 := by decide +kernel

theorem gap (b : Bool) (tail : Row) (k : Nat) :
    ¬ Penta.Tern.Screen (row b tail) (3*k+1) := by
  rintro ⟨q,s,p⟩
  change Has (frame (row b tail) (3*k+1)) (-19) 19 q at p
  have low : q &&& ones 19=127234 &&& ones 19 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases l : i<19
    · rw [p i l,field b tail k i l]
    simp [l]
  have e : ∀ v, observation q v=observation 127234 v := by
    intro v
    have f : join 1 19 q v=join 1 19 127234 v := by
      unfold join
      rw [low]
    rw [observation,observation,f]
  have a := beq_iff_eq.mp (s.table ⟨0,by change 0<2;decide⟩ ⟨0,by change 0<128;decide⟩)
  have c := beq_iff_eq.mp (s.table ⟨0,by change 0<2;decide⟩ ⟨1,by change 1<128;decide⟩)
  apply difference
  rw [← e,← e]
  exact a.trans c.symm

end Rule30.DrumMirror.Active
