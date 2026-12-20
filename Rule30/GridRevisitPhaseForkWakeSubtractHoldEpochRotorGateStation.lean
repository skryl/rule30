import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationPass

/-!
A fixed detector at sites 0 through 22 sees a genuine underflow on
an arbitrarily late programmed lap. A one-site alternative keeps all
three lower bits running but prevents every report. The lap number
selects the initial alignment, independently of the one input bit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenTile.Restart (under Past Bar)
open HiddenFollow.Phase (eff)
open Ruler (frame)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4300

def detector : Detector where
  start := 0
  pattern := List.ofFn fun i : Fin 23 => marker.testBit i.val
  nonempty := by
    intro h
    have e := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at e
    omega

theorem fires (x : Row) : detector.fires x ↔ Hit x 0 := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i hi
    exact h ⟨i,by rw [List.length_ofFn];omega⟩
  intro h i
  exact h i.val i.isLt

def wall : Row := fun i => decide (i%2=0)
def clock (f : Profile) (n : Nat) := eff ((command f false).phase n)
def cap (f : Profile) (m : Nat) := under (clock f) 1 (date f m) wall
def board (f : Profile) (m : Nat) (b : Bool) : Row := fun i =>
  if i<port f m-22 then cap f m i else
  if i<port f m then (command f b).seed.testBit (i-(port f m-22)).toNat else field (port f m) i

theorem prepared (f : Profile) (m : Nat) (b : Bool) : Ready (board f m b) (port f m) f b := by
  constructor
  · apply Field.load
    intro i a
    rw [board,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),
    show (port f m-22+↑i-(port f m-22)).toNat=i by omega]

theorem west (f : Profile) (m : Nat) (b : Bool) : Past (board f m b) (1-4*↑(date f m)) := by
  have w : Past wall 1 := fun _ _=>rfl
  intro i l
  rw [board,if_pos (by unfold port;omega)]
  exact w.underneath (j:=1) (by decide) (clock f) (date f m) i l

theorem east (f : Profile) (m : Nat) (b : Bool) (i : Int) (l : port f m+272≤i) :
    board f m b (i+4182)=board f m b i := by
  rw [board,if_neg (by omega),if_neg (by omega),board,if_neg (by omega),if_neg (by omega),
    periodic _ l]

theorem pin (f : Profile) (m : Nat) :
    board f m false (port f m-22+↑(slot f))=false ∧
    put (board f m false) (port f m-22+↑(slot f)) true=board f m true := by
  have l : slot f<22 := by cases f <;> decide
  constructor
  · have e := (prepared f m false).2 (slot f) l
    exact e.trans (by cases f <;> decide)
  funext i
  by_cases a : i<port f m-22
  · rw [put,if_neg (by omega),board,if_pos a,board,if_pos a]
  by_cases b : port f m≤i
  · rw [put,if_neg (by omega),board,if_neg a,if_neg (by omega),board,if_neg a,if_neg (by omega)]
  have e : ∀q : Fin 22,(command f true).seed.testBit q.val=
      if q.val=slot f then true else (command f false).seed.testBit q.val := by cases f <;> decide
  rw [put,board,if_neg a,if_pos (show i<port f m by omega),board,if_neg a,
    if_pos (show i<port f m by omega),e ⟨(i-(port f m-22)).toNat,by omega⟩]
  simp only [show (i=port f m-22+↑(slot f)) ↔ (i-(port f m-22)).toNat=slot f by omega]

theorem closed (f : Profile) (m : Nat) : Past (run (board f m false) (date f m)) 1 := by
  have h := prepared f m false
  apply Switch.restore (u:=clock f) (y:=wall)
  · intro i l
    rw [board,if_pos (by unfold port;omega)]
    rfl
  rw [show (1:Int)-↑(date f m)=port f m-22 by unfold port;omega]
  intro n _
  refine ⟨_,?_,rfl⟩
  intro i u
  exact h.2.phase h.1.supply n i (by omega)

theorem silent (f : Profile) (m t : Nat) : ¬detector.fires (run (board f m false) t) := by
  rw [fires]
  by_cases l : t<date f m
  · exact (prepared f m false).early l
  have v : Bar (board f m false) (date f m) (-↑(t-date f m:Nat)) 0 :=
    fun i _ h => closed f m i (by omega)
  have g : run (board f m false) t 0=true := by
    have e := v.move (by decide) (t-date f m) 0 (by omega) (by decide)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  intro z
  have a := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,g] at a
  exact Bool.false_ne_true a.symm

theorem first (f : Profile) (m : Nat) :
    detector.fires (run (board f m true) (date f m)) ∧
    ∀t,t<date f m → ¬detector.fires (run (board f m true) t) := by
  have a := prepared f m true
  have e : board f m true (port f m-23)=board f m false (port f m-23) := by
    rw [board,if_pos (by omega),board,if_pos (by omega)]
  have z := a.arrive
  rw [e] at z
  have q := (prepared f m false).arrive 0 (by decide)
  have u : run (board f m false) (date f m) 0=true := closed f m _ (by decide)
  rw [Int.natCast_zero,Int.add_zero,u] at q
  have d : ∀b,true=(endWord f false b).testBit 0 → endWord f true b=marker := by cases f <;> decide
  rw [d _ q] at z
  refine ⟨(fires _).mpr z,?_⟩
  intro t l
  rw [fires]
  exact a.early l

theorem alarm (f : Profile) (m : Nat) (b : Bool) : detector.eventually (board f m b) ↔ b=true := by
  constructor
  · rintro ⟨t,h⟩
    cases b with
    | false => exact False.elim (silent f m t h)
    | true => rfl
  rintro rfl
  exact ⟨date f m,(first f m).1⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
