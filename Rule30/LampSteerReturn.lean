import Rule30.QuickLibrarySteerHeard

/-! A seven-bit subcase of the steering comparison resolves the
one-pass uncertainty in when the returning marker is formed. -/
namespace Rule30.LampSteer
open Packet Plan.Packed Quick.Seven.Library.Steer
open Quick.Seven.Library.Steer.Motor
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private structure Stage where
  width : Nat
  words : List Nat

/-- Each set covers all possible extensions to its east. -/
private def states : Nat → Stage
  | 0 => ⟨37,[0x14ea9c7f2a]⟩
  | 1 => ⟨32,[0x9e9c7f2a]⟩
  | 2 => ⟨29,[0x3dc7f2a,0x13dc7f2a]⟩
  | 3 => ⟨26,[0x347f2a,0x1347f2a,0x2347f2a,0x2b47f2a,0x3347f2a,0x3b47f2a]⟩
  | 4 => ⟨21,[0x4df2a,0xadf2a,0xedf2a,0x14df2a,0x1edf2a]⟩
  | 5 => ⟨15,[0x6aa,0x16aa,0x26aa,0x46aa]⟩
  | 6 => ⟨11,[0x78a]⟩
  | _ => ⟨4,[4]⟩

private theorem closure : ∀ k : Fin 7,
    (states k.val).words.all (fun v =>
      Motor.test (states k.val).width v (states (k.val+1)).width
        (states (k.val+1)).words) = true := by decide +kernel

variable {x : Row} {j : Int} {w : Nat}

private theorem transfer (h : Front x j 37 0x14ea9c7f2a) (k : Nat) (le : k≤7) :
    ∃ b∈(states k).words, Front (run x (11*k)) (j+↑k) (states k).width b := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero]
    exact ⟨_,List.mem_cons_self,h⟩
  | succ k ih =>
    obtain ⟨a,ha,f⟩ := ih (by omega)
    have eq := List.all_eq_true.mp (closure ⟨k,by omega⟩) a ha
    rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc]
    exact f.goes eq

private theorem entry (h : Ready x j w) (l : w%128=83) :
    Front x j 37 0x14ea9c7f2a := by
  have low : Has x (j+↑(30:Nat)) 7 83 := by
    intro i hi
    rw [show j+↑(30:Nat)=j+30 by omega,h.data,←l,show (128:Nat)=2^7 by decide,
      Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact ⟨h.head.rail,h.head.word.append low⟩

theorem protectedStart (h : Ready x j w) (l : w%128=83) (far : 19≤j) {t : Nat} (lt : t<77) :
    ∃ s, ∀ i≤0, run x t i = wall s i := by
  obtain ⟨_,_,f⟩ := transfer (entry h l) (t/11) (by omega)
  refine ⟨j+↑(t/11)+25*↑(t%11),?_⟩
  intro i hi
  have u : run (run x (11*(t/11))) (t%11) i=run (wall (j+↑(t/11))) (t%11) i :=
    light_cone (fun k _ _ => f.rail k (by omega))
  rw [run_wall,←run_add,show 11*(t/11)+t%11=t by omega] at u
  exact u

theorem enter (h : Ready x j w) (l : w%128=83) :
    Front (run x 77) (j+7) 4 4 := by
  obtain ⟨b,hb,f⟩ := transfer (entry h l) 7 (by decide)
  change b ∈ [4] at hb
  rw [List.mem_singleton] at hb
  subst b
  exact f

theorem west (h : Ready x j w) (l : w%128=83) :
    Present (run x 142) (j-12) false := by
  have f := enter h l
  rw [show (142:Nat)=77+65 by decide,run_add,show j-12=j+7-19 by omega]
  exact west_entry f.rail f.word

end Rule30.LampSteer
