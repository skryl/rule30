import Rule30.CanalAncestryEight

/-! The 32-tick threshold is attained. The warning and the effect
of editing its site are two distinct statements. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
open Packet

private def match9 (v : Nat) (_ z : Nat) := agree 9 z v

private theorem reached {p t z v : Nat} (b : Int) (h : inspect (match9 v) t p z=true) :
    Quiet (lay b p z) b t ∧ Has (run (lay b p z) t) (b+1) 9 v := by
  obtain ⟨a,w,g,d⟩ := inspected h b
  refine ⟨fun j u => (a.1 j u).2,?_⟩
  rw [d]
  have f : Has (lay b (p+t) w) (b+1) 9 w := fun _ _ => (upper _ _ _ _).symm
  exact f.replace (by decide) g

theorem sharp (b : Int) :
    let x := lay b 11 0x10e76cf6de
    Quiet x b 31 ∧ (11+31)%13=3 ∧ run x 31 (b+5)=true ∧ run x 39 (b+1)=false := by
  have h : inspect (match9 0x1a) 31 11 0x10e76cf6de=true := by decide +kernel
  obtain ⟨s,d⟩ := reached b h
  refine ⟨s,by decide,?_,?_⟩
  · rw [show b+5=b+1+↑(4:Nat) by omega,←d 4 (by decide)]
    decide
  rw [show 39=31+8 by decide,run_add,east ((wall (lower _ _ _) s).phase (by decide)) d]
  decide

def clear (x : Row) (b : Int) : Row := fun j => if j=b+5 then false else x j

private theorem edited {x : Row} {b : Int} {v : Nat} (l : Lower x b 3)
    (h : Has x (b+1) 9 v) :
    run (clear x b) 8 (b+1)=incoming (v &&& 0x1ef) := by
  apply east
  · intro i
    rw [clear,if_neg (by omega),l]
  intro i hi
  have m : ∀ j : Fin 9,(0x1ef:Nat).testBit j.val=decide (j.val≠4) := by decide
  rw [clear,Nat.testBit_and,m ⟨i,hi⟩,h _ hi]
  by_cases e : i=4
  · rw [if_pos (by omega)]; simp [e]
  simp [e,show b+1+↑i≠b+5 by omega]

def Trial (b : Int) (z : Nat) (out : Bool) :=
  let x := lay b 10 z
  First x b 40 ∧ run x 32 (b+5)=true ∧ run (clear (run x 32) b) 8 (b+1)=out

private theorem sample (b : Int) {z v : Nat} (h : inspect (match9 v) 32 10 z=true)
    (m : v.testBit 4=true) : Trial b z (incoming (v &&& 0x1ef)) := by
  obtain ⟨q,w⟩ := reached b h
  have l := lower b 10 z
  have r := ((w 4 (by decide)).symm.trans m)
  rw [show b+1+↑(4:Nat)=b+5 by omega] at r
  exact ⟨(exact l q (by decide) (by decide)).mpr r,r,edited ((wall l q).phase (by decide)) w⟩

theorem contrast (b : Int) : Trial b 0xf5826774 true ∧ Trial b 0x23be7bcc false := by
  constructor
  · exact sample (v:=0x1e) b (by decide +kernel) (by decide)
  exact sample (v:=0x7a) b (by decide +kernel) (by decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
