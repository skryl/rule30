import Rule30.BobbinLogicTailBoundaryPulseHome

/-! The stationary detector works from tick zero. A proposed early
report conflicts with the ten blank sensor ticks after launch. If
the launch is much later but the receiving ray is bounded, the early
report would instead require a high beyond the initial light cone. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Home
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open HiddenTile
open Holly.Home.Nine (sensor detector found)

variable {x : Tape} {n d t T : Nat} {b p : Bool}

def origin (T n : Nat) : Int := (T:Int)-↑(n+9:Nat)
def install (x : Tape) (T n : Nat) := Fir.view (RingScan.row x) (origin T n)
def dates (d T t : Nat) :=
  ∃k : Nat,t=T+(Bobbin.stride*k+952) ∧ Bobbin.last d≤k

theorem installed (x : Tape) (T n : Nat) :
    Rule30.run (install x T n) T=center (steps x T) (n+9) := by
  rw [install,Fir.view_run,←run_eq]
  funext i
  rw [center,Fir.view,Fir.view,RingScan.saved,origin]
  congr 1
  omega

theorem launch (hn : 2≤n) (h : Mark (steps x T) n (register b))
    (g : drop (steps x T) n=stock d p) :
    Bobbin.Ready (Rule30.run (install x (T+7) n) (T+7)) d (mode p b) := by
  rw [installed,steps_add]
  exact enter d hn h g

theorem absent {r : Row} (h : Bobbin.Ready (Rule30.run r T) d (mode p b))
    (l : t<T) (u : T≤t+3386) : ¬found r t := by
  intro y
  obtain ⟨j,e⟩ := Holly.Home.Nine.high (T+700-t)
  rw [←y _ (by omega),show t+(T+700-t+j.val)=T+(Holly.Home.Nine.period*0+(700+j.val)) by omega,
    run_add,h.blank] at e
  contradiction

theorem earlier (h : Bobbin.Ready (Rule30.run (install x T n) T) d (mode p b))
    (limit : T≤3386 ∨ n≤2499) (l : t<T) : ¬found (install x T n) t := by
  by_cases u : T≤t+3386
  · exact absent h l u
  intro y
  obtain ⟨j,e⟩ := Holly.Home.Nine.high 0
  rw [Nat.zero_add,←y _ (by omega),install,Fir.view_run,Fir.view] at e
  have a : (↑(t+j.val:Nat):Int)<origin T n+sensor := by
    unfold origin sensor
    omega
  have v := Cascade.ahead (RingScan.row x) 0 (RingScan.blank x) (t+j.val)
    (↑(t+j.val:Nat)-(origin T n+sensor)) (by omega)
  rw [Cascade.frame,show (0:Int)+↑(t+j.val:Nat)-(↑(t+j.val:Nat)-(origin T n+sensor))=
    origin T n+sensor by omega,e] at v
  contradiction

theorem reports (h : Bobbin.Ready (Rule30.run (install x T n) T) d (mode p b))
    (limit : T≤3386 ∨ n≤2499) (t : Nat) :
    detector.fires (Rule30.run (install x T n) t) ↔ (p ^^ b)=true ∧ dates d T t := by
  by_cases l : t<T
  · exact iff_of_false (fun e => earlier h limit l (Holly.Home.Nine.confirmed e))
      (by rintro ⟨_,k,a,_⟩;omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [run_add,(h.alarm r).2]
  constructor
  · rintro ⟨k,e,z⟩
    rw [Bobbin.vacant] at z
    unfold mode at z
    split at z
    · exact ⟨by assumption,k,by omega,(Bobbin.exhausted d k).mp z⟩
    exact ((Bobbin.live (Or.inr rfl) d k).ne z).elim
  rintro ⟨z,k,e,l⟩
  refine ⟨k,by omega,?_⟩
  rw [Bobbin.vacant,mode,if_pos z]
  exact (Bobbin.exhausted d k).mpr l

theorem alarm (hn : 2≤n) (h : Mark (steps x T) n (register b))
    (g : drop (steps x T) n=stock d p) (limit : T≤3379 ∨ n≤2499) (t : Nat) :
    detector.fires (Rule30.run (install x (T+7) n) t) ↔
      (p ^^ b)=true ∧ dates d (T+7) t :=
  reports (launch hn h g) (by omega) t

end Field.Pair.BoundaryPulse.Home

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
