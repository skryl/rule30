import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartStep

/-!
One common left tail and one common right tail for every choice
of script and data. Only the finite interval from 6 to 200 varies.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

def base : Row := Tempo.endless ⟨false,false,false,false⟩
def bank (p : Script) := frame base (12+phase p)
def board (s : Reg) : Row := fun i=>
  if i<6 then false else if i<57 then s.seed.testBit (i-6).toNat else bank s.script i
def fixed : Row := frame base 6

theorem rangePhase : ∀p : Script,phase p<96 ∧ (12+phase p)%12=6 := by decide +kernel

theorem timing (p : Script) : Clocked (bank p) p := by
  intro t i l
  let n := 2*t+1
  let u : Pulse.State := ⟨false,false,false,false⟩
  have a := (Tempo.live n false u).1.drive (k:=phase p+t) (by
    have e := (rangePhase p).1
    unfold n poll;omega) i l
  rw [bank,←Ruler.add,show 12+phase p+t=12+(phase p+t) by omega]
  rw [←Ruler.add] at a
  refine a.trans ?_
  apply light_cone
  intro j _ b
  symm
  exact Tempo.common _ _ _ (by
    have e := (rangePhase p).1
    unfold Dual.tap pads n;omega)

theorem init (s : Reg) : Clocked (board s) s.script ∧ Has (board s) 6 51 s.seed := by
  have g : Agree (board s) (bank s.script) 57 := by
    intro i l;rw [board,if_neg (by omega),if_neg (by omega)]
  constructor
  · intro t i l
    rw [g.front _ _ (by omega)]
    exact timing s.script t _ l
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),show ((6:Int)+↑i-6).toNat=i by omega]

def pad := Weighted.code Weighted.pad
def repeated := pad ||| (pad <<< 20) ||| (pad <<< 40)

theorem padCheck : (∀i : Fin 44,repeated.testBit i.val=pad.testBit (i.val%20)) ∧
    Packet.agree 20 (Packet.evolve repeated 12) pad=true := by decide +kernel

theorem after12 : Agree (frame base 12) base 201 := by
  intro i l
  let k := (i-201).toNat/20
  let j : Int := 201+20*↑k
  have u : Has base j 44 repeated := by
    intro r a
    rw [base,Tempo.endless,Tempo.east _ _ _ (by unfold j;omega),Tempo.stock,
      if_neg (by unfold j;omega),show (j+↑r-201).toNat%20=r%20 by unfold j;omega]
    exact padCheck.1 ⟨r,a⟩
  have v := (Dial.advance (b:=20) u 12 (by decide)).replace (Nat.le_refl _) padCheck.2
  have e : j+↑((i-201).toNat%20)=i := by unfold j k;omega
  have a := v ((i-201).toNat%20) (by omega)
  rw [e] at a
  refine a.symm.trans ?_
  rw [base,Tempo.endless,Tempo.east _ _ _ (by omega),Tempo.stock,if_neg (by omega)]
  rfl

theorem repeat12 (n : Nat) : Agree (frame base (12*n)) base 201 := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact fun _ _=>rfl
  | succ n ih =>
    rw [Nat.mul_succ,Ruler.add]
    exact fun i l=>(ih.front _ _ l).trans (after12 i l)

theorem exteriors (s : Reg) :
    (∀i,i<6 → board s i=false) ∧
    (∀i,201≤i → board s i=fixed i) ∧
    ∀i,201≤i → fixed (i+20)=fixed i := by
  refine ⟨fun _ l=>if_pos l,?_,?_⟩
  · intro i l
    have q := (rangePhase s.script).2
    have e := (repeat12 ((12+phase s.script)/12)).front 6 i l
    rw [←Ruler.add,show 12*((12+phase s.script)/12)+6=12+phase s.script by omega] at e
    rw [board,if_neg (by omega),if_neg (by omega)]
    exact e
  intro i l
  have a : Agree (view base 20) base 201 := by
    intro j q
    rw [view,Int.add_comm]
    exact (Tempo.period _).2 _ q
  have g := a.front 6 i l
  rw [focus,view,Int.add_comm] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
