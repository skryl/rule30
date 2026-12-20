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
def clock (n : Nat) := eff ((command false).phase n)
def cap (m : Nat) := under clock 1 (date m) wall
def board (m : Nat) (b : Bool) : Row := fun i =>
  if i<port m-22 then cap m i else
  if i<port m then (command b).seed.testBit (i-(port m-22)).toNat else field (port m) i

theorem prepared (m : Nat) (b : Bool) : Ready (board m b) (port m) b := by
  constructor
  · apply Field.load
    intro i a
    rw [board,if_neg (by omega),if_neg (by omega)]
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),
    show (port m-22+↑i-(port m-22)).toNat=i by omega]

theorem west (m : Nat) (b : Bool) : Past (board m b) (1-4*↑(date m)) := by
  have w : Past wall 1 := fun _ _=>rfl
  intro i l
  rw [board,if_pos (by unfold port;omega)]
  exact w.underneath (j:=1) (by decide) clock (date m) i l

theorem east (m : Nat) (b : Bool) (i : Int) (l : port m+272≤i) :
    board m b (i+4182)=board m b i := by
  rw [board,if_neg (by omega),if_neg (by omega),board,if_neg (by omega),if_neg (by omega),
    periodic _ l]

theorem pin (m : Nat) : board m false (port m-21)=false ∧
    put (board m false) (port m-21) true=board m true := by
  constructor
  · rw [board,if_neg (by omega),if_pos (by omega),show (port m-21-(port m-22)).toNat=1 by omega]
    decide
  funext i
  by_cases a : i<port m-22
  · rw [put,if_neg (by omega),board,if_pos a,board,if_pos a]
  by_cases b : port m≤i
  · rw [put,if_neg (by omega),board,if_neg a,if_neg (by omega),board,if_neg a,if_neg (by omega)]
  have e : ∀q : Fin 22,(command true).seed.testBit q.val=
      if q.val=1 then true else (command false).seed.testBit q.val := by decide
  rw [put,board,if_neg a,if_pos (show i<port m by omega),board,if_neg a,
    if_pos (show i<port m by omega),e ⟨(i-(port m-22)).toNat,by omega⟩]
  simp only [show (i=port m-21) ↔ (i-(port m-22)).toNat=1 by omega]

theorem closed (m : Nat) : Past (run (board m false) (date m)) 1 := by
  have h := prepared m false
  apply Switch.restore (u:=clock) (y:=wall)
  · intro i l
    rw [board,if_pos (by unfold port;omega)]
    rfl
  rw [show (1:Int)-↑(date m)=port m-22 by unfold port;omega]
  intro n _
  refine ⟨_,?_,rfl⟩
  intro i u
  exact h.2.phase h.1.supply n i (by omega)

theorem silent (m t : Nat) : ¬detector.fires (run (board m false) t) := by
  rw [fires]
  by_cases l : t<date m
  · exact (prepared m false).early l
  have v : Bar (board m false) (date m) (-↑(t-date m:Nat)) 0 :=
    fun i _ h => closed m i (by omega)
  have g : run (board m false) t 0=true := by
    have e := v.move (by decide) (t-date m) 0 (by omega) (by decide)
    rw [Nat.add_sub_of_le (by omega)] at e
    exact e
  intro z
  have a := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,g] at a
  exact Bool.false_ne_true a.symm

theorem first (m : Nat) :
    detector.fires (run (board m true) (date m)) ∧
    ∀t,t<date m → ¬detector.fires (run (board m true) t) := by
  have a := prepared m true
  have e : board m true (port m-23)=board m false (port m-23) := by
    rw [board,if_pos (by omega),board,if_pos (by omega)]
  have z := a.arrive
  rw [e] at z
  have q := (prepared m false).arrive 0 (by decide)
  have u : run (board m false) (date m) 0=true := closed m _ (by decide)
  rw [Int.natCast_zero,Int.add_zero,u] at q
  have d : ∀b,true=(endWord false b).testBit 0 → endWord true b=marker := by decide
  rw [d _ q] at z
  refine ⟨(fires _).mpr z,?_⟩
  intro t l
  rw [fires]
  exact a.early l

theorem alarm (m : Nat) (b : Bool) : detector.eventually (board m b) ↔ b=true := by
  constructor
  · rintro ⟨t,h⟩
    cases b with
    | false => exact False.elim (silent m t h)
    | true => rfl
  rintro rfl
  exact ⟨date m,(first m).1⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station
