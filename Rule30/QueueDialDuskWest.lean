import Rule30.QueueDialMirrorResult

/-! The moving orbit of 000000111111 is complemented after 34 ticks, and returns after 68. Check the entire finite cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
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

private def reel : Nat :=
  0x9006ff89276d98a60d80a7f592a6d58aa7559aa63582a7d591a6e353cacbd0caf052fad251dae6d381cfe7239dce6b38c2003f024fdb4a2b5d2a63582a0d5faa455baa255daa6d58aa055f6a48dbf142eb334c2bbd44ab7549abe343c7cb974e9b3e2c830fc0
def word (t : Nat) := (reel >>> (12*(t%68))) &&& 4095
def phase (i : Int) : Fin 12 := ⟨(i%12).toNat,by omega⟩
def wheel (t : Nat) (i : Fin 12) := (word t).testBit i.val
def sky (i : Int) := wheel 0 (phase i)

theorem flipped (i : Int) : sky (i+78)= !sky i := by
  have h : phase (i+78)=phase i+6 := by
    apply Fin.ext;simp only [phase,Fin.add_def];omega
  rw [sky,h,sky]
  exact (by decide : ∀a:Fin 12,wheel 0 (a+6)= !wheel 0 a) _

theorem one (n : Nat) (i : Fin 12) :
    localRule (wheel n i) (wheel n (i+1)) (wheel n (i+2))=wheel (n+1) i := by
  have f : ∀t:Fin 68,∀a:Fin 12,
      localRule (wheel t.val a) (wheel t.val (a+1)) (wheel t.val (a+2))=wheel (t.val+1) a := by
    decide +kernel
  have g := f ⟨n%68,by omega⟩ i
  simp only [wheel,word,Nat.mod_mod,Nat.mod_add_mod] at g
  exact g

theorem cycles (t : Nat) (i : Int) : frame sky t i=wheel t (phase i) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    have a : phase (i+1)=phase i+1 := by
      apply Fin.ext;simp only [phase,Fin.add_def];omega
    have b : phase (i+2)=phase i+2 := by
      apply Fin.ext;simp only [phase,Fin.add_def];omega
    rw [Ruler.add,frame,run,run,Rule30.step,Int.natCast_one,show i+1-1=i by omega,
      show i+1+1=i+2 by omega,ih,ih,ih,a,b,one]

theorem invert (i : Int) : frame sky 34 i= !sky i := by
  rw [cycles,sky];exact (by decide : ∀a:Fin 12,wheel 34 a= !wheel 0 a) _

theorem odd (j : Nat) : 2^j%17≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

def witness (t : Nat) := Odometer.first (fun i => ((word t) ^^^ (word 0)).testBit i) 11
theorem diff (j : Nat) :
    witness (2^j)<12 ∧
    (word (2^j)).testBit (witness (2^j))≠(word 0).testBit (witness (2^j)) := by
  have f : ∀t:Fin 68,t.val≠0 → witness t.val<12 ∧
      (word t.val).testBit (witness t.val)≠(word 0).testBit (witness t.val) := by decide +kernel
  have g := f ⟨2^j%68,by omega⟩ (by change 2^j%68≠0;have := odd j;omega)
  simp only [witness,word,Nat.mod_mod] at g
  exact g

def anchor (j : Nat) : Int := ↑(witness (2^j))-12*(↑(2^j:Nat)+1)
theorem far (j : Nat) : anchor j+2*↑(2^j:Nat)<0 := by
  have : 0<(↑(2^j:Nat):Int) := by exact_mod_cast Nat.two_pow_pos j
  have g := (diff j).1
  unfold anchor;omega

theorem transient (j : Nat) : frame sky (2^j) (anchor j)≠sky (anchor j) := by
  have e : (phase (anchor j)).val=witness (2^j) := by
    have g := (diff j).1
    simp only [phase,anchor];omega
  rw [cycles,sky,wheel,wheel,e]
  exact (diff j).2

theorem boundary (x : Row) (c : Int) (west : ∀i<c,x i=sky (i-c))
    (t : Nat) (i : Int) (h : i+2*↑t<c) : frame x t i=frame sky t (i-c) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,west i (by omega)]
  | succ n ih =>
    rw [Ruler.add,Ruler.add sky]
    conv => lhs; rw [frame,run,run,Rule30.step]
    conv => rhs; rw [frame,run,run,Rule30.step]
    rw [
      Int.natCast_one,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    congr 2 <;> omega


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
