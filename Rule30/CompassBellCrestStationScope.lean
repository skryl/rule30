import Rule30.CompassBellCrestStationMount

/-!
A fixed five-cell window in the moving frame. The time parameter is
ordinary elapsed Rule 30 time, with no supplied input or source state.
The readout of this window repeats after 104 ticks on each trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Ruler (frame)
open Transit.Stride (Repeat)
open Pulse (Word)

structure Scope where
  low : Bool
  flag : Bool
  side : Bool
  tag : Bool
  head : Bool
  deriving DecidableEq, Repr

def look (x : Row) (t : Nat) : Scope :=
  let f (i : Int) := run x t (52+i+↑t)
  ⟨f (-4),f 2,f 6,f 9,f 10⟩

def Scope.signal (s : Scope) := !s.low && s.flag && s.head

def Scope.decode (s : Scope) : Nat × Word :=
  if s.flag then (1,if s.low then [false,true] else [true]) else
  if s.low && s.tag then (2,[]) else
  if !s.head then (1,[false,true]) else
  if s.side then (2,[true]) else
  (0,if s.low then [true] else [true,false])

private theorem flat : Packet.Has HeadPilot.flat (-4) 20 0x55550 := by
  have v : ∀ i : Fin 20, (0x55550:Nat).testBit i.val=HeadPilot.flat (-4+↑i.val) :=
    by decide +kernel
  exact fun i h => v ⟨i,h⟩

private theorem cycle : Repeat HeadPilot.flat 8 (-4) := by
  intro i h
  by_cases s : 0≤i
  · rw [HeadPilot.alternating _ _ s, HeadPilot.flat, Bool.eq_iff_iff,
      decide_eq_true_iff,decide_eq_true_iff]
    omega
  have b := Quad.Glider.after (m:=4) flat 8 (by decide)
  let j := (i+4).toNat
  have c : j<4 := by unfold j;omega
  have z : ∀ k : Fin 4, (Packet.evolve 0x55550 8).testBit k.val=false :=
    by decide +kernel
  have e := (b j c).symm.trans (z ⟨j,c⟩)
  rw [show -4+(j:Int)=i by unfold j;omega] at e
  rw [e,HeadPilot.flat,decide_eq_false (by omega)]

def record (t : Nat) : Scope :=
  let v := Packet.evolve HeadPilot.word (t%26)
  ⟨(Packet.evolve 0x55550 (t%8)).testBit 0,v.testBit 2,v.testBit 6,
    v.testBit 9,v.testBit 10⟩

theorem lower (t : Nat) :
    frame HeadPilot.seed t (-4)=(Packet.evolve 0x55550 (t%8)).testBit 0 := by
  rw [HeadPilot.lower _ _ (by decide),cycle.modulo _ _ (by decide)]
  exact (Quad.Glider.after (m:=1) flat (t%8) (by omega) 0 (by decide)).symm

theorem reading (b : Bool) (t : Nat) :
    look (line b) t=record (start b+t) := by
  unfold look record
  dsimp only
  rw [during _ _ _ (by decide),during _ _ _ (by decide),during _ _ _ (by decide),
    during _ _ _ (by decide),during _ _ _ (by decide),lower,
    show (2:Int)=↑(2:Nat) by rfl,show (6:Int)=↑(6:Nat) by rfl,
    show (9:Int)=↑(9:Nat) by rfl,show (10:Int)=↑(10:Nat) by rfl,
    HeadPilot.upper _ _ (by decide),HeadPilot.upper _ _ (by decide),
    HeadPilot.upper _ _ (by decide),HeadPilot.upper _ _ (by decide)]

theorem repeats {t u : Nat} (b : Bool) (e : t%104=u%104) :
    look (line b) t=look (line b) u := by
  rw [reading,reading,record,record,
    show (start b+t)%26=(start b+u)%26 by omega,
    show (start b+t)%8=(start b+u)%8 by omega]

theorem rawPulses (b : Bool) (t : Nat) (e : t%2=0) :
    (look (line b) t).flag=true ↔ t%26=6 := by
  have p : ∀ i : Fin 13, (record (2*i.val+1)).flag=true ↔ i.val=0 := by
    decide +kernel
  let i := ((start b+t)%26)/2
  have h : i<13 := by unfold i;omega
  have f := p ⟨i,h⟩
  change (record (2*i+1)).flag=true ↔ i=0 at f
  have s : start b%26=21 := by cases b <;> decide
  rw [reading]
  unfold record at f ⊢
  dsimp only at f ⊢
  rw [show (start b+t)%26=(2*i+1)%26 by unfold i;omega,f]
  unfold i;omega

theorem aliases :
    look (line true) 396=look (line true) 292 ∧
    look (line true) 396=look (line false) 136 := by
  refine ⟨repeats _ (by decide),?_⟩
  rw [reading,reading]
  rfl

theorem sameExterior (i : Int) (h : -4≤i) :
    run (line true) 396 (52+i+396)=run (line false) 136 (52+i+136) := by
  rw [show (396:Int)=↑(396:Nat) by rfl,show (136:Int)=↑(136:Nat) by rfl,
    during _ _ _ h,during _ _ _ h]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
