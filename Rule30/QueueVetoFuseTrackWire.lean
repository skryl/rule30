import Rule30.QueueVetoFuseTrack
import Rule30.CompassQueueFlareBack

/-! Listen continuously from the initial row. With the contact
placed sufficiently far to the east, the earlier history is forced
even if a different preparation produced the same contact. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Mill (slide slideRun)
open Packet (Has evolve)
open Center.Reverse (word)
set_option maxRecDepth 8192
set_option Elab.async false

open FuseLine (pulse First)
open Mill.Socket (bare)

def siteAt (T : Nat) : Int := 19+104*↑T
def hops (T : Nat) := 8*T+1
def date (T : Nat) := 209*T+43
def beat (t : Nat) := bit (105+39*↑t)

theorem noBeat (t : Nat) : ¬(2≤t ∧ beat (t-2)=false ∧ beat (t-1)=true ∧ beat t=false) := by
  have e (j : Nat) : run bare (j+1) (FuseLine.place 0)=beat j := by
    rw [FuseLine.background,beat]
    exact same (by omega)
  rintro ⟨a,b,c,d⟩
  apply FuseLine.quiet 0 (t+1)
  rw [pulse,show t+1-2=t-2+1 by omega,show t+1-1=t-1+1 by omega,e,e,e]
  exact ⟨by omega,b,c,d⟩

variable {x y : Row} {T t : Nat}

def Ready (x : Row) (T : Nat) := Face (run x T) (siteAt T)

theorem before (h : Ready x T) (e : t≤T) :
    ∀ i≤0, run x t i=bit (105+39*↑t+i) := by
  have g := h.1
  rw [show T=t+(T-t) by omega,run_add,show t+(T-t)=T by omega] at g
  intro i l
  rw [Back.past g i (by unfold siteAt;omega)]
  exact same (by unfold siteAt;omega)

theorem afterLock (h : Face y (siteAt T)) (b : y (siteAt T)=false) (u : Nat) :
    run y u 0=beat (T+u) := by
  rw [shielded h b u _ (by unfold siteAt;omega),beat]
  exact same (by unfold siteAt;omega)

theorem silent (h : Ready x T) (b : run x T (siteAt T)=false) (t : Nat) :
    ¬pulse x 0 t := by
  have z (u : Nat) : run x u 0=beat u := by
    by_cases l : u≤T
    · rw [before h l _ (by decide),Int.add_zero];rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show T≤u by omega)
    rw [run_add];exact afterLock h b k
  rw [pulse,z,z,z]
  exact noBeat t

theorem current (h : Ready x T) (b : run x T (siteAt T)=true) :
    FuseLine.live (run x (T+17)) (0+13*↑(hops T)) := by
  rw [run_add,show (0:Int)+13*↑(hops T)=siteAt T-6 by unfold siteAt hops;omega]
  exact high h b

theorem clean (h : Ready x T) (b : run x T (siteAt T)=true) (l : t+5<date T) :
    run x t 0=beat t := by
  by_cases e : t≤T
  · rw [before h e _ (by decide),Int.add_zero];rfl
  by_cases r : t<T+17
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show T≤t by omega)
    rw [run_add,Cut.baseRun h.1 k _ (by unfold siteAt;omega),beat]
    exact same (by unfold siteAt;omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show T+17≤t by omega)
  have d := FuseLine.clean (current h b) (n:=hops T) (t:=k) (by unfold date at l;unfold hops;omega)
  rw [Int.add_sub_cancel,←run_add,FuseLine.background] at d
  rw [d,beat]
  exact same (by unfold hops;omega)

theorem report (h : Ready x T) (b : run x T (siteAt T)=true) :
    First x 0 (date T) ∧ FuseLine.live (run x (date T)) 0 := by
  have a := current h b
  have g := FuseLine.renew a (hops T)
  rw [←run_add,Int.add_sub_cancel,show T+17+26*hops T=date T by unfold date hops;omega] at g
  refine ⟨FuseLine.endFirst (by unfold date;omega) ?_ ?_,g⟩
  · intro t e
    rw [pulse,clean h b (by omega),clean h b (by omega),clean h b e]
    exact noBeat t
  intro i
  have u := FuseLine.repeatBit a (n:=hops T) (by unfold hops;omega) i
  rw [Int.add_sub_cancel,←run_add,show T+17+(26*hops T-5+i.val)=date T-5+i.val by
    unfold date hops;omega] at u
  exact u

end Rule30.QueueVeto.FuseTrack
