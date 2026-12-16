import Rule30.DoubleRelayReelStationRefrainRead

/-! With one high then only lows, a first flag is missed. Its physical
return writes the next enable bit. Every subsequent flag is received.
A one-site input change leaves both detectors silent forever. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open Siren (flag)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def flow : Feed.Stream := fun i => decide (i=0)
def issue (a : Bool) (r : Row) := seed flow (a,false) true r
def event (a : Bool) (t : Nat) := a=true ∧ ∃k,t=moment (k+1)
def noFlag : Siren.Quad := (false,false,true,true)

theorem initial (a : Bool) (r : Row) : Live (issue a r) flow 0 (a,false) true := start _ _ _ _

theorem inputSite (r : Row) (j : Int) : issue true r j≠issue false r j ↔ j=3 := by
  rw [issue,issue,seed,seed]
  split
  · simp_all;omega
  split
  · have u : ∀k : Fin 8,(Feed.row (true,false) true).testBit k.val≠
        (Feed.row (false,false) true).testBit k.val ↔ k.val=3 := by decide +kernel
    exact (u ⟨j.toNat,by omega⟩).trans (by simp;omega)
  simp_all;omega

variable {x : Row} {a : Bool} {k t : Nat}

theorem firstReturn (g : Live x flow 0 (a,false) true) :
    Live (run x period) flow 1 (true,a) true := by
  cases a <;> exact g.next

theorem feedback (g : Live x flow 0 (a,false) true) :
    packet (run x 66)=(if a then flag else noFlag) ∧ listen (run x 66)=false ∧
    run x period 7=a ∧ packet (run x (period+66))=flag ∧
    listen (run x (period+66))=run x period 7 := by
  have d := firstReturn g
  have e : run x period 7=a := (Prod.mk.inj d.data.read.1).2
  rw [run_add x period 66,e,(read g.ready).1,(read g.ready).2]
  exact ⟨by cases a <;> rfl,by cases a <;> rfl,rfl,offer d.ready⟩

theorem later (g : Live x flow 0 (a,false) true) (u : Nat) :
    ∃b,Live (run x (period*(u+2))) flow (u+2) (!a,b) false := by
  induction u with
  | zero =>
    rw [show period*(0+2)=period+period by omega,run_add]
    exact ⟨true,by cases a <;> exact (firstReturn g).next⟩
  | succ u ih =>
    obtain ⟨b,d⟩ := ih
    rw [show u+1+2=u+2+1 by omega,Nat.mul_succ,run_add]
    have z := d.next
    rw [show flow (u+2)=false by simp [flow]] at z
    exact ⟨a,by cases a <;> exact z⟩

theorem fields (g : Live x flow 0 (a,false) true) (k : Nat) :
    packet (run x (period*k+66))=(if a || decide (k=1) then flag else noFlag) ∧
    listen (run x (period*k+66))=(a && decide (0<k)) := by
  rcases k with _|(_|k)
  · simpa using (And.intro (feedback g).1 (feedback g).2.1)
  · rw [Nat.mul_one,(feedback g).2.2.2.1,(feedback g).2.2.2.2,(feedback g).2.2.1]
    simp
  obtain ⟨b,d⟩ := later g k
  rw [run_add,(read d.ready).1,(read d.ready).2]
  simp only [show decide (k+1+1=1)=false by simp,show decide (0<k+1+1)=true by simp]
  cases a <;> exact ⟨rfl,rfl⟩

theorem visits (g : Live x flow 0 (a,false) true) (k : Nat) :
    Siren.get (run x (period*k+12205))=flag ↔ a=true ∧ 0<k := by
  have d := (g.again k).ready
  rw [run_add,delivery d,←run_add,(fields g k).1,(fields g k).2]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun z => z.2,fun z => ⟨by simp [z.1],z⟩⟩

theorem alarm (g : Live x flow 0 (a,false) true) (t : Nat) :
    watch x t ↔ event a t := by
  rw [Siren.receipt g]
  constructor
  · rintro ⟨k,e,d⟩
    obtain ⟨z,h⟩ := (visits g k).mp d
    exact ⟨z,k-1,by rwa [Nat.sub_add_cancel h]⟩
  rintro ⟨z,k,e⟩
  exact ⟨_,e,(visits g _).mpr ⟨z,by omega⟩⟩

theorem natural (a : Bool) (r : Row) (t : Nat) :
    (watch (issue a r) t ↔ event a t) ∧ (lamp.fires (run (issue a r) t) ↔ event a t) :=
  ⟨alarm (initial a r) t,((initial a r).equivalent t).trans (alarm (initial a r) t)⟩

theorem first (g : Live x flow 0 idle true) : watch x 13138 ∧ ∀t,t<13138 → ¬watch x t := by
  refine ⟨(alarm g _).mpr ⟨rfl,0,rfl⟩,?_⟩
  intro t l w
  obtain ⟨_,k,a⟩ := (alarm g _).mp w
  unfold moment period at a
  omega

theorem sameCommands (g : Live x Siren.busy 0 idle true) :
    packet (run x 66)=flag ∧ listen (run x 66)=false ∧
    packet (run x (period+66))=flag ∧ listen (run x (period+66))=true ∧
    (∀t,t<period → ¬watch x t) ∧ watch x (period+910) := by
  rw [run_add x period 66,Wire.resume x period 910]
  have d : Live (run x period) Siren.busy 1 high true := g.next
  refine ⟨(offer g.ready).1,(offer g.ready).2,(offer d.ready).1,(offer d.ready).2,?_,?_⟩
  · intro t l w
    obtain ⟨k,e,z⟩ := (g.heard t).mp w
    have h : k=0 := by unfold moment period at e;unfold period at l;omega
    rw [h,markedAt g] at z
    exact (by decide : ¬(Feed.update idle true).1=false) z
  exact (d.heard _).mpr ⟨0,rfl,(markedAt d).mpr rfl⟩

end Rule30.DoubleRelay.Reel.Station.Refrain
