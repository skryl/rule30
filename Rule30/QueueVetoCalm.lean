import Rule30.QueueVetoCourse
import Rule30.QueueVetoCalmTable

/-! The low control uses only 117 eastern cells to finish both repairs
and enter the closed set. At 116 even the second repair can fail. -/
namespace Rule30.QueueVeto.Hops
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed MovingLink.Course
variable {x : Row} {b : Int} {w n t : Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem readyLow (h : Supply x b 117 (input false)) : west.holds x b := by
  let y := x (b+1+↑(117:Nat))
  have ok : ∀ z : Bool, ∃ v∈west.tails,
      agree 118 (join 1 117 (input false) z.toNat) (west.val v)=true := by decide +kernel
  obtain ⟨v,q,a⟩ := ok y
  exact ⟨v,q,(h.2.append (Band.literal x _)).replace (Nat.le_refl _) a⟩

private theorem enter (h : Supply x b 117 (input false)) :
    Link x b ∧ Lower (run x 53) (b+41) 11 ∧ east.holds (run x 53) (b+41) := by
  obtain ⟨g,f⟩ := Band.travel h.1 (readyLow h) nearLeg
  have r := link (e:=east) g f (by decide) (by decide +kernel)
  exact ⟨⟨h.hole 24 (by decide) (by decide) (by decide +kernel),g,r.1⟩,r⟩

private theorem close (h : Lower x b 11) (p : east.holds x b) :
    Link x b ∧ Locked (run x 53) (b+41) 11 := by
  obtain ⟨g,f⟩ := Band.travel h p farLeg
  have r := link (e:=trap) g f (by decide) (by decide +kernel)
  have m : Supply x b 41 (middle false) := ⟨h,block p (by decide) (by decide +kernel)⟩
  obtain ⟨v,q,u⟩ := r.2
  have ok : ∀ v∈trap.tails, trap.val v∈safe (11%13) := by decide +kernel
  exact ⟨⟨m.hole 33 (by decide) (by decide) (by decide +kernel),g,r.1⟩,r.1,_,ok _ q,u⟩

theorem rest (h : Supply x b 117 (input false)) :
    Steps x b 2 ∧ Locked (run x 106) (b+82) 11 ∧ Off x b := by
  obtain ⟨i,g,e⟩ := enter h
  obtain ⟨j,q⟩ := close g e
  rw [←run_add,show b+41+41=b+82 by omega] at q
  have s : Steps x b 2 := by
    intro k l
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simpa using i
    simpa using j
  refine ⟨s,q,s.silent ?_⟩
  rw [show b+41*↑(2:Nat)=b+82 by omega]
  exact q.forever

def broken := 0x7c16c9614be5927af46e5e17e22f16

private theorem miss (b : Int) : ¬Lower (run (lay b 11 broken) 106) (b+82) 11 := by
  have c : inspect (fun _ z => z.testBit 81) 106 11 broken=true := by decide +kernel
  obtain ⟨_,z,f,g⟩ := inspected c b
  intro h
  have k := h.current
  rw [g,show b+82=b+1+↑(81:Nat) by omega,upper,f] at k
  contradiction

theorem minimumLow (n : Nat) :
    (∀ y d, Supply y d n (input false) → Locked (run y 106) (d+82) 11) ↔ 117≤n := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro l
    have p : Has (lay 0 11 broken) (0+1) 116 broken := fun i _ => (upper _ _ _ _).symm
    have q : Has (lay 0 11 broken) (0+1) 116 (input false) :=
      p.replace (Nat.le_refl _) (by decide +kernel)
    exact miss 0 (h _ _ ⟨lower 0 11 broken,fun j r => q j (by omega)⟩).1
  intro g y d h
  exact (rest ⟨h.1,fun i k => h.2 i (by omega)⟩).2.1

end Rule30.QueueVeto.Hops
