import Rule30.WatchHeadCanalTwinGateBoard

/-! Site −3 is observed starting at tick zero. No gate or reset is
needed to ignore initial samples, even on the diagnostic trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet
open Meter.Thirteen
open Two (Data)
set_option Elab.async false

def beat (t : Nat) :=
  if t<17 then (0xeef8:Nat).testBit t else ground (4+(t-17)) 3
def report (a : Bool) := 17+date a

structure History (y : Nat → Row) (p : Data) : Prop where
  early : ∀t<17, y t (-3)=beat t
  start : Start (y 17) p
  future : ∀t, y (17+t)=run (y 17) t

variable {x : Row} {u v w a : Bool} {t : Nat} {p : Data} {y : Nat → Row}

theorem Wired.early (h : Wired x u v w) (l : t<17) : run x t (-3)=beat t := by
  have z : ∀i : Fin 17,(evolve brass i.val).testBit (160-i.val)=beat i.val :=
    by decide +kernel
  have s := h.2.1.after (m:=161-t) t (by omega)
  have f := s (160-t) (by omega)
  rw [show (-163:Int)+↑t+↑(160-t:Nat)= -3 by omega] at f
  exact f.symm.trans (z ⟨_,l⟩)

theorem Wired.history (h : Wired x u v w) : History (run x) (result u v w) :=
  ⟨fun _ l => h.early l,h.start,fun i => run_add x 17 i⟩

theorem dark (h : ∀i≤t, y i (-3)=beat i) : ¬Cycle.alarm y t := by
  rintro ⟨e,r,s,p,q⟩
  rw [h _ (by omega)] at r s p q
  by_cases l : t<20
  · have f : ∀i : Fin 20,3≤i.val → ¬(beat (i.val-3)=true ∧ beat (i.val-2)=false ∧
        beat (i.val-1)=false ∧ beat i.val=true) := by decide +kernel
    exact f ⟨_,l⟩ e ⟨r,s,p,q⟩
  have g : ∀i : Fin 13,¬(ground i.val 3=true ∧ ground (i.val+1) 3=false ∧
      ground (i.val+2) 3=false ∧ ground (i.val+3) 3=true) := by decide +kernel
  have f := g ⟨(4+(t-3-17))%13,by omega⟩
  simp only [beat,if_neg (show ¬t-3<17 by omega),if_neg (show ¬t-2<17 by omega),
    if_neg (show ¬t-1<17 by omega), if_neg (show ¬t<17 by omega)] at r s p q
  simp only [ground,field,Nat.mod_mod,
    show ((4+(t-3-17))%13+1)%13=(4+(t-2-17))%13 by omega,
    show ((4+(t-3-17))%13+2)%13=(4+(t-1-17))%13 by omega,
    show ((4+(t-3-17))%13+3)%13=(4+(t-17))%13 by omega] at f
  exact f ⟨r,s,p,q⟩

theorem History.live (h : History y (a,false)) (t : Nat) : y t (-3)=beat t := by
  by_cases l : t<17
  · exact h.early t l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [h.future,beat,if_neg l,Nat.add_sub_cancel_left]
  exact (h.start.silent i).1

theorem History.rings (h : History y (a,true)) :
    (∀i<report a, y i (-3)=beat i) ∧ y (report a) (-3)=true ∧ beat (report a)=false ∧
      FirstAt (Cycle.alarm y) (report a) := by
  have l (i : Nat) (e : i<report a) : y i (-3)=beat i := by
    by_cases f : i<17
    · exact h.early i f
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt f)
    have k : j<date a := by unfold report at e;omega
    rw [h.future,(h.start.schedule (by simpa [limit] using Nat.le_of_lt k : j≤_)).1,
      tone,if_neg (Nat.ne_of_lt k),beat,if_neg f,Nat.add_sub_cancel_left]
  have g : y (report a) (-3)=true := by
    rw [report,h.future,(h.start.schedule (by simp [limit] : date a≤_)).1]
    simp [tone]
  have r : 3≤report a ∧ beat (report a-3)=true ∧ beat (report a-2)=false ∧
      beat (report a-1)=false ∧ beat (report a)=false := by cases a <;> decide +kernel
  exact ⟨l,g,r.2.2.2.2,
    ⟨r.1,(l _ (by omega)).trans r.2.1,(l _ (by omega)).trans r.2.2.1,
      (l _ (by omega)).trans r.2.2.2.1,g⟩,fun i e => dark (t:=i) (fun k u => l k (by omega))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
