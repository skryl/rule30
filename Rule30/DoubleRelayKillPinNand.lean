import Rule30.DoubleRelayKillPinLogic

/-!
The two generated digits reach an ordinary NAND on the restart pin.
On input 11 either earlier singleton write can be changed independently.
Each such intervention makes the first contact high and keeps the
whole future empty-word detector silent.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime)
open PeriodTest.Pulse (Packets complete)
set_option Elab.async false

def nand (z : Bits) := !(z.1 && z.2)
def detected (s : Supply) (b : Bool) (t : Nat) := revise s nand b t (-535)

variable (s : Supply) (b : Bool)

theorem nandGate (z : Bits) :
    let x := input s (logic nand) z
    let a := run x 13795 (-301)
    let c := run x 33493 (-301)
    let u := time (finished s 0)
    (a,c)=z ∧ run x u (-303)=(!(a && c)) ∧ run x (u+2) (-301)=(!(a && c)) := by
  have e : Renew.spin (logic nand) z 0=some z := rfl
  obtain ⟨u,v,w,_⟩ := computed s nand e
  rw [writes,index,index,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at u v w
  simp only [nand] at v w
  exact ⟨u,v,w⟩

theorem nandControl :
    let x := input s (logic nand) both
    let t := time (finished s 0)
    run x t (-303)=false ∧ revise s nand b t (-303)=true := by
  have e := control s nand b
  rw [show nand both=false by rfl,show nand (removed b)=true by cases b <;> rfl] at e
  exact e

theorem criterion (z : Bits) (k : Nat) :
    Renew.spin (logic nand) z k=none ↔ z=both ∧ 0<k := by
  have u (j : Nat) :
      Renew.spin (logic nand) z (j+1)=if z=both then none else some (pick true) := by
    induction j with
    | zero => cases z;decide +revert +kernel
    | succ j ih => rw [Renew.spin,ih];split <;> rfl
  cases k with
  | zero => simp [Renew.spin]
  | succ j => rw [u];split <;> simp_all

theorem nandHalt (z : Bits) :
    Halts CTS.next CTS.halted (CTS.initial (Renew.tag s.later (logic nand)) (start s.initial z))
      ↔ z=both := by
  rw [Renew.halts]
  exact ⟨fun ⟨_,g⟩ => ((criterion _ _).mp g).1,
    fun u => ⟨1,(criterion _ _).mpr ⟨u,by decide⟩⟩⟩

theorem normal (z : Bits) (t : Nat) :
    complete (Beat.trace (input s (logic nand) z)) t ↔
      ∃ i,t=6566*i+6034 ∧ z=both ∧ turns s.later≤i := by
  rw [detector]
  apply exists_congr
  intro i
  rw [criterion]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro l
    by_cases u : i<turns s.later
    · rw [Nat.div_eq_of_lt u] at l;omega
    omega
  exact fun l => Nat.div_pos l (positive _)

theorem nandPackets :
    Packets (detected s b) (fun i => result s (logic nand) (if i<slot b then both else removed b) i) := by
  intro i
  dsimp only
  by_cases d : i<slot b
  · rw [if_pos d]
    obtain ⟨p,r,x,v,g⟩ := packets s (logic nand) both i
    refine ⟨p,r,x,v,?_⟩
    intro t lo hi
    rw [detected,revise,splice,if_pos (by unfold writeTime;omega)]
    exact g _ lo hi
  rw [if_neg d]
  refine ⟨Flow.script (command s (logic nand)),i+1,_,rewritten _ _ _ _ (by omega),?_⟩
  intro t lo hi
  rw [detected,revise,splice,if_neg (by unfold writeTime;omega),splice,
    if_neg (by unfold writeTime;omega),Beat.trace,←run_add,
    show writeTime i-writeTime (slot b)+(t-663)=6566*i+t-writeTime (slot b) by unfold writeTime;omega]

theorem suppress (t : Nat) : ¬complete (detected s b) t := by
  rw [(nandPackets _ _).view.complete]
  rintro ⟨i,_,g⟩
  rw [stopped,criterion] at g
  by_cases u : i<slot b
  · have v : i<turns s.later := by unfold slot at u;unfold turns;split at u <;> omega
    rw [Nat.div_eq_of_lt v] at g
    omega
  rw [if_neg u] at g
  exact (show removed b≠both by cases b <;> decide) g.1

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
