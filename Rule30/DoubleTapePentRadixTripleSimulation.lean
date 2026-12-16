import Rule30.DoubleTapePentRadixTripleTag

/-! The three commands see the old tape. The successive writes
produce the new tape and issue the next commands without any reset. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
open Ivy.Fifo (line)
open Hub (first second third)
open Seven (Bits)

variable {x : Row} {s : Start}

theorem Loaded.read (g : Loaded x s) (k : Nat) :
    let w := line program (word s) k
    InputScan (orbit x k) rules k (w.head?.getD false) (w[1]?.getD false) (w[2]?.getD false) := by
  have h := (g.after k).scan
  have a := (fitsAll s k).bits
  rwa [first,second,third,a.1,a.2.1,a.2.2,Bool.not_not] at h

theorem Loaded.branch (g : Loaded x s) (k : Nat) :
    let w := line program (word s) k
    line program (word s) (k+1)=if run (orbit x k) 60242 4289 then
      w.tail++Ivy.Fifo.table program k else w.tail := by
  dsimp only
  rw [Ivy.Fifo.tick,(g.read k).one.bit]
  cases line program (word s) k <;> rfl

theorem Loaded.writes (g : Loaded x s) (k : Nat) :
    let z := orbit x k
    (run z 64348 2402,run z 66389 1460,run z 68430 518)=Bits (line program (word s) (k+1)) := by
  have h := (g.after k).feedback
  have v := g.read (k+1)
  rw [orbit,Nat.mul_succ,run_add] at v
  have a := h.2.2.2
  rw [run_add,run_add,run_add] at a
  dsimp only
  rw [←a.1,←a.2.1,←a.2.2,orbit,v.one.bit,v.two.bit,v.three.bit]
  rfl

def Related (c : CTS.Config program) (x : Row) :=
  ∃s z k,Loaded z s ∧ c=Ivy.Fifo.config program (word s) k ∧ x=orbit z k

def simulation : Simulation (@CTS.next program) (@CTS.halted program) detector where
  Rel := Related
  finish := by
    rintro _ _ ⟨s,z,k,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add]
    exact (g.report _).2.mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨s,z,k,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨s,z,k+1,g,(Ivy.Fifo.config.succ program (word s) k).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l b
    rw [orbit,←run_add,(g.report _).2] at b
    obtain ⟨r,e,q⟩ := b
    have u : k=r := by unfold anchor period at *;omega
    exact h (u.symm ▸ q : line program (word s) k=[])

theorem domain :
    ∃e : Encoding,∀s,simulation.Rel (CTS.initial program (word s)) (e.row (word s)) := by
  obtain ⟨e,g⟩ := installation
  exact ⟨e,fun s => ⟨s,e.row (word s),0,g _,rfl,rfl⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Tag
