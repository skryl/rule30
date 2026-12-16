import Rule30.QueueDialDawnResult

/-! A real startup collision separates the scheduled theorem from an always-on detector. It uses just the first eleven zeros of the compiled delay. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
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

private def bank : Row := fun i => if i<0 then sky i else false

private theorem close (x : Row) (h : ∀i≤10,x i=bank i) (n : Nat) (i : Int) (l : i+↑n≤10) :
    run x n i=run bank n i := by
  induction n generalizing i with
  | zero => exact h _ (by omega)
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem below (n : Nat) (u : Word) (e : n<11) :
    ((List.replicate 11 false++u)[n]?).getD false=false := by
  rw [List.getElem?_eq_getElem (by simp;omega),List.getElem_append_left (by simp;omega),
    List.getElem_replicate];rfl

private theorem agreement (w v : Word) (e : w=List.replicate 11 false++v) :
    ∀i≤10,initial w i=bank i := by
  have g : mask w=false := by rw [e];rfl
  intro i h
  rw [initial,label,g,zeroLabel,e,bank]
  split
  · rfl
  rw [List.append_assoc]
  exact below _ _ (by omega)

def cold (p : CTS.Program) (w : Word) := block (pad p w) 14+6

theorem before (p : CTS.Program) (w : Word) : cold p w<pulse p w 0 := by
  have f : 6<block (pad p w) 14 := by
    have l := Nat.lt_two_pow_self (n:=(pad p w+14)*(pad p w+14))
    have g := Nat.le_mul_of_pos_left (pad p w+14) (by omega : 0<pad p w+14)
    unfold block Penta.Path.begin;omega
  have h := Glide.doubled (pad p w) 14
  have q : block (pad p w) (14+1)<block (pad p w) 69 := Penta.Path.grows (by omega)
  rw [cold,pulse,mark,first];omega

theorem startBit (p : CTS.Program) (w v : Word) (e : w=List.replicate 11 false++v) :
    glyph (seed p w) (cold p w)=true := by
  have l : block (pad p w) 14+6<block (pad p w) (14+1) := by
    have h := Glide.doubled (pad p w) 14
    have f : 6<block (pad p w) 14 := Nat.lt_of_le_of_lt
      (Nat.le_trans (by omega : 6≤pad p w+14)
        (Nat.le_mul_of_pos_left _ (by omega : 0<pad p w+14))) Nat.lt_two_pow_self
    omega
  have f (j : Nat) (a : j≤12) :
      spot (seed p w) (cold p w) j=frame bank 6 (-14+↑j) := by
    rw [cold,east _ _ _ _ _ l,offset,show mask w=false by rw [e];rfl,if_neg (by decide : ¬false=true),
      Nat.zero_add,Clock.row,show (clock w).P=1 from rfl,Nat.one_mul,frame,frame]
    exact close _ (agreement w v e) _ _ (by omega)
  rw [literal,f 0 (by decide),f 1 (by decide),f 3 (by decide),f 4 (by decide),f 6 (by decide),
    f 7 (by decide),f 12 (by decide)]
  decide +kernel

theorem padded {Q : Type} [DecidableEq Q] {p : Penta.Counter.Program Q}
    (d : Penta.Twin.Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) :
    ∃v,Penta.Twin.install d s=List.replicate 11 false++v := by
  have h := d.positive
  have l : 16≤Penta.Twin.capacity (s.x+s.y+1) :=
    Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 2≤2*(s.x+s.y+1) by omega)
  have f : 11≤Penta.Twin.warmup d (s.x+s.y+1) := by
    unfold Penta.Twin.warmup
    have g := Nat.le_mul_of_pos_left (Penta.Twin.capacity (s.x+s.y+1)-1)
      (show 0<d.A-10*d.F by omega)
    omega
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le f
  rw [Penta.Twin.install,Penta.Twin.scheduled,Penta.Twin.delay,g,Nat.add_comm 11 k,
    show List.replicate (k+11) false=List.replicate 11 false++List.replicate k false by rfl,List.append_assoc]
  exact ⟨_,rfl⟩

theorem startup (p : Two.CM.Table) (s : Two.CM.State) :
    let q := Penta.Pulse.source
    let w := Penta.Pulse.input p s
    cold q w<pulse q w 0 ∧ glyph (seed q w) (cold q w)=true := by
  intro q w
  obtain ⟨v,h⟩ : ∃v,w=List.replicate 11 false++v :=
    padded Penta.Pulse.timing Penta.Pulse.wide
      (DoubleRelay.Bobbin.Universal.initial (Two.CM.program p) (Two.CM.start p s))
  exact ⟨before q w,startBit q w v h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
