import Rule30.QueueDialFlintPath

/-! The downstream word is real even before the first command. This collision shows why a bare temporal search still needs an enable signal. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

private theorem packet (w v : Word) (e : w=List.replicate 56 false++v) :
    Packet.Has (initial w) (-13) 69 8065 := by
  intro i h
  have a : (8065:Nat).testBit i=(if (-13:Int)+i<0 then sky (-13+i) else false) :=
    (by decide +kernel : ∀k:Fin 69,(8065:Nat).testBit k.val=
      (if (-13:Int)+k.val<0 then sky (-13+k.val) else false)) ⟨_,h⟩
  rw [a,initial]
  split
  · rfl
  have g : mask w=false := by rw [e];rfl
  have h₁ : ((-13:Int)+i).toNat<56 := by omega
  rw [label,g,zeroLabel,e,List.append_assoc,List.getElem?_eq_getElem (by simp;omega),
    List.getElem_append_left (by simp;omega),List.getElem_replicate]
  rfl

def firstFlash (p : CTS.Program) (w : Word) := block (pad p w) 12+10

theorem earlyPrint (p : CTS.Program) (w v : Word) (e : w=List.replicate 56 false++v) :
    firstFlash p w+24<pulse p w 0 ∧ printAt (single (seed p w)) (firstFlash p w)=true := by
  have h : block (pad p w) 12+34<block (pad p w) (12+1) := by
    have l := Glide.doubled (pad p w) 12
    have m : 64≤block (pad p w) 12 :=
      Nat.pow_le_pow_right (by decide : 0<2) (show 6≤(pad p w+12)*(pad p w+12) by
        exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0<pad p w+12)))
    omega
  refine ⟨?_,?_⟩
  · have u : block (pad p w) (12+1)<block (pad p w) 69 := Penta.Path.grows (by omega)
    rw [firstFlash,pulse,mark,first];omega
  have f (u : Nat) (l : u≤34) :
      single (seed p w) (block (pad p w) 12+u)=(Packet.evolve 8065 u).testBit 0 := by
    have ge : base w+13≤(pad p w+12)*(pad p w+12) := by
      have f := Nat.le_mul_of_pos_left (pad p w+12) (by omega : 0<pad p w+12)
      have g := ample p w
      unfold needed at g;omega
    obtain ⟨k,q⟩ : 2^(base w+13)∣block (pad p w) 12 := Nat.pow_dvd_pow 2 ge
    let t := block (pad p w) 12+u
    have z : t<B (pad p w+12+1) := by
      rw [show block (pad p w) (12+1)=B (pad p w+12+1) by unfold block;rw [Nat.add_assoc]] at h
      unfold t;omega
    have g : Penta.Path.lag t=pad p w+12 :=
      Penta.Path.focus (Nat.le_add_right ..) z
    change single (seed p w) t=_
    rw [single,Penta.Path.site,g,shifted,
      show ↑t-↑(pad p w+12:Nat)-1+↑(pad p w)= -13+↑t by omega,←frame,←unit]
    unfold t
    rw [offset,show mask w=false by rw [e];rfl,if_neg (by decide : ¬false=true),Nat.zero_add,
      Nat.add_comm (block _ _) u,q,(clock w).periodic _ _ _ _ (by have := west w 13;omega)]
    rw [Clock.row,show (clock w).P=1 from rfl,Nat.one_mul,frame]
    simpa only [Int.natCast_zero,Int.add_zero] using ((packet w v e).after u (m:=1) (by omega) 0 (by decide)).symm
  simp only [printAt,ink,firstFlash,Nat.add_assoc]
  rw [f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega),
    f _ (by omega),f _ (by omega),f _ (by omega)]
  decide +kernel

private theorem padded {Q : Type} [DecidableEq Q] {p : Penta.Counter.Program Q}
    (d : Penta.Twin.Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) :
    ∃v,Penta.Twin.install d s=List.replicate 56 false++v := by
  have h := d.positive
  have l : 16≤Penta.Twin.capacity (s.x+s.y+1) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 2≤2*(s.x+s.y+1) by omega)
  have f : 56≤Penta.Twin.warmup d (s.x+s.y+1) := by
    unfold Penta.Twin.warmup
    have g := Nat.mul_le_mul_left (d.A-10*d.F)
      (show 15≤Penta.Twin.capacity (s.x+s.y+1)-1 by omega)
    have q := Nat.mul_comm (d.A-10*d.F) (Penta.Twin.capacity (s.x+s.y+1)-1)
    omega
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le f
  rw [Penta.Twin.install,Penta.Twin.scheduled,Penta.Twin.delay,g,Nat.add_comm 56 k,
    show List.replicate (k+56) false=List.replicate 56 false++List.replicate k false by rfl,List.append_assoc]
  exact ⟨_,rfl⟩

theorem startup (p : Two.CM.Table) (s : Two.CM.State) :
    let q := Penta.Pulse.source
    let w := Penta.Pulse.input p s
    firstFlash q w+24<pulse q w 0 ∧ printAt (single (seed q w)) (firstFlash q w)=true := by
  intro q w
  obtain ⟨v,h⟩ : ∃v,w=List.replicate 56 false++v :=
    padded Penta.Pulse.timing Penta.Pulse.wide
      (DoubleRelay.Bobbin.Universal.initial (Two.CM.program p) (Two.CM.start p s))
  exact earlyPrint q w v h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
