import Rule30.WatchHeadCanalLaneWake

/-! At the child launch both trajectories have the same western half.
On the changed input the western front has crossed the entire carrier
and combines with the lower rays during the last eleven ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
open Packet

variable {x : Row} {a : Int}

theorem bright (h : High x a 0 seed) (m : Nat) :
    Has (run x (T m)) (a+↑(T m)) 12 0xa23 := by
  have p := h.sample m 3545 1 (u:=26946) (by decide) (by decide)
    points.2.2.2.2.2.2.2.2.1
  intro i l
  have k := p i
  rw [frame,←T,show a+↑i+↑(T m)=a+↑(T m)+↑i by omega] at k
  rw [k]
  exact (by decide +kernel : ∀ i : Fin 12, (0xa23:Nat).testBit i.val=body 0 0x9a23 i.val) ⟨i,l⟩

theorem approach (h : High x a 0 seed) (m : Nat) :
    Has (run (miss x a m) (D m)) (a+↑(D m)) 22 0x4817b := by
  have p : High (frame x (D m)) a 26935 0x4817b := by
    rw [show D m=span*(533*m*3545+1)+26935 by unfold D T P span;omega,Ruler.add]
    exact (h.repeat sound points.2.2.2.2.2.2.2.2.2 _).check sound (by decide)
      points.2.2.2.2.2.2.2.1
  intro i l
  have b := enough m
  have k := p i
  rw [frame,show a+↑i+↑(D m)=a+↑(D m)+↑i by omega] at k
  rw [earlier _ _ (by unfold input;omega),k]
  exact (by decide +kernel : ∀ i : Fin 22,
    (0x4817b:Nat).testBit i.val=body 26935 0x4817b i.val) ⟨i,l⟩

theorem dim (h : High x a 0 seed) (m : Nat) :
    Has (run (miss x a m) (T m)) (a+↑(T m)) 12 0xa3e := by
  have b := enough m
  have u := travel (m:=m) h (D m) (by omega)
  rw [arrived,show input a m-↑(D m)=a+↑(D m)+↑(22:Nat) by unfold input;omega] at u
  have v := ((approach h m).append u).after (m:=12) 11 (by decide)
  rw [←run_add,b.2.1,show a+↑(D m)+↑(11:Nat)=a+↑(T m) by omega] at v
  exact v.replace (by decide) (by decide +kernel)

theorem shared (m : Nat) (t : Nat) (l : t<T m) (i : Int) (q : i≤a+↑t+1) :
    run (miss x a m) t i=run x t i :=
  earlier _ _ (by unfold input;omega)

theorem endpoints (h : High x a 0 seed) (m : Nat) :
    x (input a m)=true ∧ miss x a m (input a m)=false ∧
    run x (T m) (a+↑(T m))=true ∧ run (miss x a m) (T m) (a+↑(T m))=false := by
  have p := enough m
  refine ⟨?_,by rw [miss,trial,if_pos rfl],?_,?_⟩
  · rw [input,show a+2*↑(T m)=a+↑(2*T m:Nat) by omega,h,body,if_neg (by omega),rail,
      show (2*T m+2*0)%36=0 by omega]
    decide
  · have q := bright h m 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at q
    rw [←q];decide
  have q := dim h m 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [←q];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
