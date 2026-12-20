import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStation

/-!
At time T−3 the two histories agree everywhere from site −3 east,
except for site −1. Setting that one site suffices to choose the exact
23-cell report at T, in either direction. The absence of every future
report on the ordinary silent input is proved separately in Station.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
open LampStop.Octave.Half.Band (Layer)
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

def decision (m : Nat) := 4352*m+2324
def atFlag (m : Nat) (b : Bool) := run (board .enable m b) (decision m)
def code (b z : Bool) := 0x3ed9ea+4*b.toNat+z.toNat

theorem decision_step (b z : Bool) :
    Layer free 23 (wide .enable b z) 2324=code b z := by
  cases b <;> cases z <;> decide +kernel

theorem dispatch (m : Nat) (b : Bool) :
    Strip (atFlag m b) (-3) 23 (code b (echo (board .enable m false (port .enable m-23)) m)) := by
  have h := prepared .enable m b
  have a : Supply (frame (board .enable m b) (4352*m)) (port .enable m) := by
    rw [show 4352*m=272*(16*m) by omega]
    exact h.1.supply.tail _
  have z := fly (h.laps m) (finish .enable b _).1 (a 2324)
  have e : board .enable m b (port .enable m-23)=board .enable m false (port .enable m-23) := by
    rw [board,if_pos (by omega),board,if_pos (by omega)]
  rw [decision_step,←Ruler.add,e] at z
  intro i l
  have v := z i l
  rw [frame,show port .enable m-↑(23:Nat)+↑i+↑(4352*m+2324:Nat)= -3+↑i by unfold port date;rw [delay];omega] at v
  exact v

theorem signal (m : Nat) (b : Bool) : atFlag m b (-1)=b := by
  have p : ∀b z,(code b z).testBit 2=b := by decide
  exact (dispatch m b 2 (by decide)).trans (p _ _)

theorem toggle (m : Nat) (b d : Bool) (i : Int) (l : -3≤i) :
    put (atFlag m b) (-1) d i=atFlag m d i := by
  by_cases h : i<20
  · have z : ∀b c r,∀u : Fin 23,(code c r).testBit u.val=
        if u.val=2 then c else (code b r).testBit u.val := by decide
    let n := (i+3).toNat
    have a : n<23 := by unfold n;omega
    have q (c : Bool) := dispatch m c n a
    have e : -3+(↑n:Int)=i := by unfold n;omega
    have p := q b
    have r := q d
    rw [e] at p r
    rw [put,p,r,z b d _ ⟨n,a⟩]
    simp only [show i= -1 ↔ n=2 by omega]
  rw [put,if_neg (by omega)]
  have s : port .enable m≤i-↑(decision m) := by unfold port date decision;rw [delay];omega
  have a : ∀p,port .enable m≤p → board .enable m b p=board .enable m d p := by
    intro p u
    rw [board,if_neg (by omega),if_neg (by omega),board,if_neg (by omega),if_neg (by omega)]
  have g := Ruler.same a (decision m) _ s
  rwa [frame,frame,Int.sub_add_cancel] at g

theorem exact_window (m : Nat) (b d : Bool) (n : Nat) (l : n≤3) (i : Int) (z : 0≤i) :
    run (put (atFlag m b) (-1) d) n i=run (board .enable m d) (decision m+n) i := by
  rw [run_add]
  apply light_cone
  intro p lo _
  exact toggle m b d p (by omega)

theorem select (m : Nat) (b d : Bool) (n : Nat) (l : n≤3) :
    detector.fires (run (put (atFlag m b) (-1) d) n) ↔ n=3 ∧ d=true := by
  have e : detector.fires (run (put (atFlag m b) (-1) d) n) ↔
      detector.fires (run (board .enable m d) (decision m+n)) := by
    rw [fires,fires]
    constructor <;> intro h i u
    · rw [←exact_window m b d n l _ (by omega)]
      exact h i u
    rw [exact_window m b d n l _ (by omega)]
    exact h i u
  rw [e]
  constructor
  · intro a
    have r := (alarm .enable m d).mp ⟨_,a⟩
    subst d
    refine ⟨?_,rfl⟩
    apply Classical.byContradiction
    intro w
    exact (first .enable m).2 _ (by unfold decision date;rw [delay];omega) a
  rintro ⟨rfl,rfl⟩
  rw [show decision m+3=date .enable m by unfold decision date;rw [delay]]
  exact (first .enable m).1

theorem arithmetic (m : Nat) :
    let v := initial.roll (16*m+8)
    let y := frame (board .enable m true) (272*(16*m+8))
    v.value=0 ∧ v.low.value=0 ∧
    frame y 148 (port .enable m-21)=atFlag m true (-1) ∧
    frame y 272 (port .enable m-22)=true ∧ frame (suppress y (port .enable m)) 124 (port .enable m-22)=false ∧
    detector.fires (run (board .enable m true) (date .enable m)) := by
  have g := prepared .enable m true
  have a : At (board .enable m true) (port .enable m) initial := g.2
  have e : (initial.roll (16*m+8)).value=0 := by
    rw [(initial.arithmetic _).1,show initial.value=8 by decide]
    omega
  have w := a.decisive g.1.supply (16*m+8) e
  refine ⟨e,?_,?_,w.2.2.1,w.2.2.2.1,(first .enable m).1⟩
  · unfold Word.value at e;omega
  rw [←Ruler.add,frame,show 272*(16*m+8)+148=decision m by unfold decision;omega,
    show port .enable m-21+↑(decision m)= -1 by unfold port decision date;rw [delay];omega]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
