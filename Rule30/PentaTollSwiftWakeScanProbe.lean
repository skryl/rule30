import Rule30.PentaTollSwiftWakeScanCausal

/-!
The same single-bit test with a fixed three-tick translation on
the seven-cell counter seeds. The reporting seed of the three-cell
test stays silent here. Its companion first reports at tick five.
A separate change to just the generated result at tick one causes
the first seed's first report here to move from never to tick 125.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan.Counter
open Reach.Probe (on off switch)
set_option Elab.async false
set_option maxHeartbeats 2100000

def path (t : Nat) : Int := watch (t+3)-3
def alarm (y : Row) (s t : Nat) := run y (t-s) (path t)=true
private def east (x : Row) : Row := fun i => x (i-3)

variable {y : Row} {k s t e : Nat}

theorem none (t : Nat) : ¬alarm on 0 t := by
  rw [alarm,Nat.sub_zero,path,Reach.Probe.later,Int.sub_add_cancel,Nat.add_comm 3]
  exact dark _

private theorem moved (x : Row) (t : Nat) (i : Int) :
    run (east x) t i=run x t (i-3) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1-3=i-3-1 by omega,show i+1-3=i-3+1 by omega]

private theorem right (v : Rightmost y (run on s) (↑s-↑k)) :
    Rightmost (east y) (run (row []) (s+3)) (↑(s+3:Nat)-↑k) := by
  rw [show (↑(s+3:Nat):Int)-↑k=↑s-↑k+3 by omega,Nat.add_comm s]
  constructor
  · rw [east,Int.add_sub_cancel,←Reach.Probe.later];exact v.1
  intro i l
  rw [east,v.2 _ (by omega),Reach.Probe.later,Int.sub_add_cancel]

private theorem read (y : Row) (s t : Nat) :
    alarm y s t ↔ heard (east y) (s+3) (t+3) := by
  rw [alarm,heard,moved,path,show t+3-(s+3)=t-s by omega]

theorem initial (v : Rightmost y (run on s) (↑s-↑k)) (l : s+3≤date k) (p : k%2=0) :
    alarm y s (date k-3) ∧ alarm y s (date k-3+1) ∧
    ∀ t,s≤t → t<date k-3 → ¬alarm y s t := by
  have g := pulse (right v) l
  rw [if_pos p] at g
  rw [read,read,Nat.sub_add_cancel (by omega),show date k-3+1+3=date k+1 by omega]
  refine ⟨g.1,g.2,fun t b a => ?_⟩
  rw [read]
  exact prior (right v) (by omega) (by omega)

theorem repeating (v : Rightmost y (run on s) (↑s-↑k)) (l : s+3≤start e)
    (a : first k≤e) :
    ∃ u,u<duration e ∧ alarm y s (start e-3+u) := by
  obtain ⟨u,b,g⟩ := reports (right v) l a
  exact ⟨u,b,by rwa [read,show start e-3+u+3=start e+u by omega]⟩

theorem ordinary : Rightmost off (run on 0) (↑(0:Nat)-↑(0:Nat)) := by
  rw [run,Int.sub_self]
  exact ⟨by decide,fun i l => (Reach.Probe.difference.2.2 _ (by omega)).symm⟩

theorem generated : Rightmost switch (run on 1) (↑(1:Nat)-↑(2:Nat)) := by
  have g := Stream.single (run on 1) (-1)
  rw [show (↑(1:Nat):Int)-↑(2:Nat)= -1 by decide]
  exact ⟨g.1,fun i b => g.2 i (by omega)⟩

theorem five :
    alarm off 0 5 ∧ alarm off 0 6 ∧ ∀ t,0≤t → t<5 → ¬alarm off 0 t :=
  initial (s:=0) (k:=0) ordinary (by decide) (by decide)

theorem delayed :
    alarm switch 1 125 ∧ alarm switch 1 126 ∧ ∀ t,1≤t → t<125 → ¬alarm switch 1 t :=
  initial (s:=1) (k:=2) generated (by decide) (by decide)

theorem later (e : Nat) (b : 7≤e) :
    (∃ u,u<duration e ∧ alarm off 0 (start e-3+u)) ∧
    (∃ u,u<duration e ∧ alarm switch 1 (start e-3+u)) := by
  have g := size e
  exact ⟨repeating (s:=0) (k:=0) ordinary (by omega) (by unfold first;omega),
    repeating (s:=1) (k:=2) generated (by omega) (by unfold first;omega)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan.Counter
