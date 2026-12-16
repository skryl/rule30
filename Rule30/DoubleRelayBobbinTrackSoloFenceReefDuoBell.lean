import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoFace

/-! The returning column is self-timed. No two lows elsewhere in the startup trace, whatever lies beyond the three-site cap. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Packet
variable {x : Row} {a d : Int} {m t : Nat}

structure FirstLow (x : Row) (a : Int) (t : Nat) : Prop where
  positive : 0<t
  previous : run x (t-1) a=false
  now : run x t a=false
  earlier : ∀j,j+1<t → ¬(run x j a=false ∧ run x (j+1) a=false)

private theorem left (h : Front x d true) (l : t<6) :
    run x t (d-2)=stock (-2+3*↑t) := by
  have a : Has x (d-7) 11 (0x21e+1024*(x (d+3)).toNat) := by
    intro j e
    by_cases b : j<7
    · rw [h.west (d-7+↑j) (by omega),show d-7+↑j-d=↑j-7 by omega]
      exact (show ∀(q : Bool)(i : Fin 7),
        (0x21e+1024*q.toNat).testBit i.val=stock (↑i.val-7)
        by decide +kernel) _ ⟨j,b⟩
    rcases (show j=7 ∨ j=8 ∨ j=9 ∨ j=10 by omega) with rfl|rfl|rfl|rfl
    · rw [show d-7+↑(7:Nat)=d by omega,h.cap.1]
      cases x (d+3) <;> rfl
    · rw [show d-7+↑(8:Nat)=d+1 by omega,h.cap.2.1]
      cases x (d+3) <;> rfl
    · rw [show d-7+↑(9:Nat)=d+2 by omega,h.cap.2.2]
      cases x (d+3) <;> rfl
    rw [show d-7+↑(10:Nat)=d+3 by omega]
    cases x (d+3) <;> rfl
  have g := a.after (m:=6-t) t (by omega) (5-t) (by omega)
  rw [show d-7+↑t+↑(5-t)=d-2 by omega] at g
  rw [←g]
  exact (show ∀(q : Bool)(j : Fin 6),
    (evolve (0x21e+1024*q.toNat) j.val).testBit (5-j.val)=stock (-2+3*↑j.val)
    by decide +kernel) _ ⟨t,l⟩

theorem priorSignal (h : Front x (a+3*m) true) (l : t<6*m) :
    run x t (a+1)=stock (1-3*↑m+3*↑t) := by
  induction m generalizing x t with
  | zero => omega
  | succ m ih =>
    by_cases e : t<6
    · by_cases f : m=0
      · subst m
        have k := left h e
        rwa [show a+3*↑(0+1:Nat)-2=a+1 by omega,
            show (-2:Int)=1-3*↑(0+1:Nat) by omega] at k
      rw [h.before (by omega) (by omega)]
      congr 1
      omega
    have y := h.move
    rw [show a+3*↑(m+1)-3=a+3*↑m by omega] at y
    have g := ih (t:=t-6) y (by omega)
    rw [←run_add,show 6+(t-6)=t by omega] at g
    rw [g]
    exact cycle (by omega)

theorem approach (h : Front x (a+3*m) true) : Front (run x (6*m)) a true := by
  induction m generalizing x with
  | zero => simpa [run] using h
  | succ m ih =>
    have y := h.move
    rw [show a+3*↑(m+1)-3=a+3*↑m by omega] at y
    rw [show 6*(m+1)=6+6*m by omega,run_add]
    exact ih y

theorem bell (h : Front x (a+3*m) true) (e : 0<m) :
    FirstLow x (a+1) (6*m) := by
  refine ⟨by omega,?_,(approach h).cap.2.1,?_⟩
  · rw [priorSignal h (by omega),cycle (j:= -2) (by omega)];rfl
  intro j l
  have w (u : Int) (p : u%3=1) : ¬(stock u=false ∧ stock (u+3)=false) := by
    let i : Fin 15 := ⟨(u%15).toNat,by omega⟩
    have v : (i.val:Int)=u%15 := by change (↑(u%15).toNat:Int)=_;omega
    rw [cycle (i:=u) (j:=↑i.val) (by omega),cycle (i:=u+3) (j:=↑i.val+3) (by omega)]
    exact (show ∀z : Fin 15,(z.val:Int)%3=1 →
      ¬(stock ↑z.val=false ∧ stock (↑z.val+3)=false) by decide +kernel) i (by omega)
  rw [priorSignal h (by omega),priorSignal h l,show 1-3*(m:Int)+3*↑(j+1)=1-3*↑m+3*↑j+3 by omega]
  exact w _ (by omega)

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
