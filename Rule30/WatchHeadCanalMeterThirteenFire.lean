import Rule30.WatchHeadCanalMeterThirteenSync

/-! A single high contact is enough to write low seven ticks later.
Neither a packet signature nor even one guard bit to the east is required. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
open Packet

def Fire (x : Row) := Lower x 0 11 ∧ x 1=true
def Writing (x : Row) (i : Nat) := Lower x (-41) (12+i) ∧ (sector 2 i).holds x (-41)

variable {x : Row} {i : Nat}

theorem Fire.now (a : Fire x) : hit x 0 := ⟨a.1.current,a.2⟩

theorem Fire.begin (a : Fire x) : Writing x 0 := by
  have p : ∀i : Fin 41,
      (0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) := by decide +kernel
  have h : Has x (-40) 41 0xb43a3761b3 := by
    intro k l
    rw [show (-40:Int)+↑k=0-↑(40-k:Nat) by omega,a.1]
    exact p ⟨_,l⟩
  have r : Has x (-40+↑(41:Nat)) 1 1 := by
    intro k l
    rw [show k=0 by omega]
    exact a.2.symm
  exact ⟨a.1.west,43,by decide,h.append r⟩

theorem Fire.advance (a : Fire x) (l : i≤7) : Writing (run x i) i := by
  induction i with
  | zero => exact a.begin
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    exact (Stage.advance u v (passes ⟨i,l⟩)).2

theorem Fire.write (a : Fire x) : Stored (run x 7) false := by
  obtain ⟨u,j,e,r⟩ := a.advance (i:=7) (by decide)
  obtain ⟨l,g⟩ := writing ⟨7,by decide⟩
  refine ⟨u.phase (by decide),?_⟩
  intro k v
  rw [←(g j e).2.2 rfl,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and]
  exact r k (Nat.lt_of_lt_of_le v l)

theorem Fire.intact (a : Fire x) (l : i<7) :
    run x i (-11)=beat 11 i ∧ run x i (-26)=beat 26 i := by
  obtain ⟨_,j,e,r⟩ := a.advance (i:=i) (by omega)
  obtain ⟨m,g⟩ := writing ⟨i,by omega⟩
  exact ⟨(r 29 (Nat.lt_of_lt_of_le (by decide) m)).symm.trans (g j e).1,
    (r 14 (Nat.lt_of_lt_of_le (by decide) m)).symm.trans (g j e).2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
