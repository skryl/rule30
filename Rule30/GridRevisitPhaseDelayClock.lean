import Rule30.GridRevisitPhaseDelayInput
import Rule30.HiddenFollowCross

/-!
Two fixed cells identify the output beat. At every earlier beat
they show 01. At the first equality they show 00 or 11. The two
cells are sampled every 9966 ticks, beginning at tick 500.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)
open Unary (Op Program Ahead)
open Tally (Placed Section mark)

def take (v : Program) : Nat → List Op
  | 0 => []
  | n+1 => v 0::take (Unary.tail v) n

theorem size (v : Program) (n : Nat) : (take v n).length=n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [take,List.length_cons,ih]

variable {x : Row} {j : Int} {p k t : Nat} {v : Program} {s : State}

theorem placed (h : Ahead x j p v) (n : Nat) : Placed x j p (Cross.sections (take v n)) := by
  induction n generalizing j p v with
  | zero => exact ⟨h.1,trivial⟩
  | succ n ih =>
    rw [take,Cross.sections,Placed,Placed]
    exact ⟨h.1,h.2.head.1,ih h.2.ahead⟩

theorem In.stage (h : In x j k) (n : Nat) :
    ∃ s t,Bridge.Arrival x (j-9966*↑n) (18+64*n) s t ∧
      Section.sample.On x (j-9966*↑n) (18+64*n) ∧
      t+mark s=2482*k+500+7484*n := by
  obtain ⟨a,b,e,w,_,f⟩ := Cross.lead (placed h.1 (2*n)) h.2
  rw [size,show j-4983*↑(2*n:Nat)=j-9966*↑n by omega,
    show 18+32*(2*n)=18+64*n by omega] at e w
  rw [size,show mark State.low=500 by rfl] at f
  exact ⟨a,b,e,w,by omega⟩

theorem above (h : s.On x j) (r : Unary.Read x j s.phase) :
    frame x (mark s) (j-659)=Tap.value s := by
  let m := j-1194
  have f : Has (view x m) 0 (span true) (body true s.phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have u : Has (view x m) (0+↑(span true)) s.width s.code := by
    intro i l
    rw [view,show m+(0+↑(span true)+↑i)=j+↑i by
      rw [show span true=1194 by rfl];unfold m;omega]
    exact (h i l).symm
  have z := Tap.left s
  rw [Tap.before,Bool.and_eq_true,Bool.and_eq_true] at z
  have y := (TagRelay.Sixteen.Ending.begin (f.append u)).advance z.1.1
  have e := (TagRelay.Sixteen.Ending.begin y.1).step z.1.2
  rw [←Ruler.add,Tap.plane] at e
  have a : 535<Tap.room s ∧
    (Plan.Packed.update 1 (Tap.middle s)).testBit 535=Tap.value s := by cases s <;> decide +kernel
  have g := e.fixed 535 a.1
  rw [view,show m+(0+↑(535:Nat))=j-659 by unfold m;omega,a.2] at g
  exact g.symm

theorem In.arrived (h : In x j k) : run x (time k) (j-159)=bit k := by
  obtain ⟨s,t,a,b,d⟩ := h.stage k
  have f : Unary.Read (frame x t) (j-9966*↑k) s.phase := (b.wait a.1).rephase a.2.2
  have l := (Tap.enter a.2.1 f).raw
  have u := above a.2.1 f
  rw [show Tap.start s+1=mark s by rfl,←Ruler.add,show t+mark s=time k by unfold time;omega,
    frame,show j-9966*↑k-↑(span true)+519+↑(time k)=j-175 by
      rw [show span true=1194 by rfl];unfold time;omega,h.raw] at l
  rw [←Ruler.add,show t+mark s=time k by unfold time;omega,frame,
    show j-9966*↑k-659+↑(time k)=j-159 by unfold time;omega] at u
  exact u.trans l.symm

theorem In.early (h : In x j k) (n : Nat) (l : n<k) :
    run x (time n) (j-175)=false ∧ run x (time n) (j-159)=true := by
  obtain ⟨s,t,a,b,d⟩ := h.stage n
  have m : mark s≤514 := by cases s <;> decide
  have g := b.wait (t:=time n) (fun i y => a.1 i (by unfold time at y;omega))
  have u : Unary.Read (frame x (time n)) (j-9966*↑n) 518 := g.rephase (by
    rw [show 18+64*n+time n=518+34*(295*n) by unfold time;omega,Nat.add_mul_mod_self_left])
  have r := u 519 (by decide)
  have q := u 535 (by decide)
  rw [frame,show j-9966*↑n-1194+↑(519:Nat)+↑(time n)=j-175 by unfold time;omega] at r
  rw [frame,show j-9966*↑n-1194+↑(535:Nat)+↑(time n)=j-159 by unfold time;omega] at q
  rw [r,q]
  decide +kernel

theorem first (u : Data) :
    let x := row u
    let k := count u
    (∀n,n<k → run x (time n) (-175)=false ∧ run x (time n) (-159)=true) ∧
    run x (time k) (-175)=decide (dot u%2=0) ∧ run x (time k) (-159)=decide (dot u%2=0) := by
  rw [←answer]
  exact ⟨(loaded u).early,(loaded u).raw,(loaded u).arrived⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay
