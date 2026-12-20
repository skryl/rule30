import Rule30.LampStopLoomGate

/-!
One changed cell reverses the entire stationary pulse train. The
raw tape observation is already complete at the time of the edit.
All earlier decisions and all later quiet ticks are included.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch Latched TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3000000

def comparison (x : Row) (d t : Nat) :=
  if t<d+2 then run x t else run (toggle (run x (d+2))) (t-(d+2))

def arrival (n : Nat) (bs : Word) := 216*width n bs.length

variable {x : Row} {b : Bool} {d t : Nat}

theorem exactly (x : Row) (d : Nat) (i : Int) :
    comparison x d (d+2) i≠run x (d+2) i ↔ i=7 := by
  rw [comparison,if_neg (by omega),Nat.sub_self,run,single]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem avoids : ∀ j : Fin 19,
    ¬∀ i : Fin 7,(0xd4:Nat).testBit i.val=tape (tail.drop j.val) (6-i.val) := by
  decide +kernel

private theorem early (p : Program x tail) (e : Emits x tail) (lt : t<19) :
    ¬pulse.fires (run x t) := by
  have u := p.skip (n:=t) (fun j hj => (e j (by change j<19;omega)).2)
    (by change t≤19;omega)
  intro a
  apply avoids ⟨t,lt⟩
  intro i
  rw [pulse_bit a _ (by omega),←u]
  congr 1
  omega

theorem switched (p : Program x linker) (h : Has x 1 16 (trit.state (stateBit b))) (t : Nat) :
    pulse.fires (run (toggle (run x 2)) t) ↔ 19≤t ∧ (t-19)%17=0 ∧ b=false := by
  obtain ⟨a,e,r⟩ := enterTail p h
  by_cases m : t<19
  · simp [early a e m,Nat.not_le_of_gt m]
  have q := restored (r.run (t-19))
  rw [←run_add,Nat.add_sub_of_le (by omega)] at q
  simpa [show 19≤t by omega] using q

theorem docked (n : Nat) (bs : Word) :
    let y := run ((layout n).row bs) (arrival n bs)
    let p := (Depth.scan (n+1) true bs).1
    Program y linker ∧ Has y 1 16 (trit.state (stateBit p)) := by
  have a := terminal (controls (prepare n) bs) (carries _ _) (approaches _ (prepared _ _))
  have e := (loaded n bs).endState
  rw [length,Nat.zero_add,phase] at e
  have r := e.reg
  rw [center,Nat.sub_self,show origin 0=1 by rfl] at r
  simp only [prepare,length] at a
  exact ⟨a,r⟩

theorem generated (n : Nat) (bs : Word) :
    let x := (layout n).row bs
    let t := arrival n bs
    run x t 7=false ∧ run x (t+1) 7=false ∧
    run x (t+2) 7=(!run x t 9) ∧ run x t 9=(Depth.scan (n+1) true bs).1 := by
  obtain ⟨a,h⟩ := docked n bs
  have u := generate a h
  have q := (h 8 (by decide)).symm
  have f (p : Bool) : (trit.state (stateBit p)).testBit 8=p := by cases p <;> decide
  rw [f] at q
  dsimp only
  exact ⟨u.1,u.2.1,by rw [run_add _ _ 2,show (9:Int)=1+↑(8:Nat) by decide,q];exact u.2.2,q⟩

theorem flipTrain (n : Nat) (bs : Word) (t : Nat) :
    let x := (layout n).row bs
    let d := arrival n bs
    pulse.fires (comparison x d t) ↔
      d+21≤t ∧ (t-(d+21))%17=0 ∧ (Depth.scan (n+1) true bs).1=false := by
  let a := arrival n bs
  dsimp only
  rw [comparison]
  by_cases e : t<arrival n bs+2
  · rw [if_pos e,report,show date n bs.length=arrival n bs+21 from rfl]
    simp [show ¬arrival n bs+21≤t by omega]
  obtain ⟨p,h⟩ := docked n bs
  rw [if_neg e,run_add _ _ 2,switched p h,Nat.sub_sub,
    show arrival n bs+2+19=arrival n bs+21 by omega,
    show 19≤t-(arrival n bs+2) ↔ arrival n bs+21≤t by omega]

theorem reversal (n : Nat) (bs : Word) :
    let x := (layout n).row bs
    (∃ t,pulse.fires (comparison x (arrival n bs) t)) ↔ ¬pulse.eventually x := by
  dsimp only
  constructor
  · rintro ⟨t,h⟩ ⟨s,g⟩
    have f := ((flipTrain n bs t).mp h).2.2
    have a := ((report n bs s).mp g).2.2
    rw [f] at a
    contradiction
  intro h
  refine ⟨arrival n bs+21,(flipTrain _ _ _).mpr ⟨Nat.le_refl _,by simp,?_⟩⟩
  apply Bool.eq_false_iff.mpr
  exact fun u => h ⟨date n bs.length,(report n bs _).mpr ⟨Nat.le_refl _,by simp,u⟩⟩

end Rule30.LampStop.Loom
