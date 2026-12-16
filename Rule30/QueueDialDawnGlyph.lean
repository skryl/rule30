import Rule30.QueueDialDawnWindow

/-! A fixed spatial seven-bit test reads 00?11?00????1, where each question mark is ignored. On a high plateau its period is 68 ticks. -/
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

def spot (x : Row) (t : Nat) (j : Nat) := run x t (Penta.Path.site t+↑j)

def bars (x : Nat → Bool) := x 12 && !x 1 && x 3 && x 4 && !x 6 && !x 7
def glyph (x : Row) (t : Nat) := gate x t && bars (spot x t)

theorem literal (x : Row) (t : Nat) :
    glyph x t=true ↔
    spot x t 0=false ∧ spot x t 1=false ∧ spot x t 3=true ∧ spot x t 4=true ∧
    spot x t 6=false ∧ spot x t 7=false ∧ spot x t 12=true := by
  have f : gate x t=(spot x t 0 ^^ spot x t 12) := by
    simp only [gate,spot,neighbor,Penta.Path.trace,Int.natCast_zero,Int.add_zero];rfl
  rw [glyph,f]
  generalize spot x t=v
  simp [bars]
  cases v 0 <;> cases v 12 <;> simp_all [and_assoc]

def stampAt (i : Fin 12) : Nat := [43,39,37,40,38,13,9,5,3,6,4,47][i.val]!
def stepBy (j : Nat) : Fin 12 := ⟨j%12,by omega⟩
def rhythm (i : Fin 12) (u : Nat) := bars (fun j => wheel u (i+stepBy j))

theorem unique (i : Fin 12) (u : Nat) : rhythm i u=decide (u%68=stampAt i) := by
  have f : ∀j:Fin 12,∀k:Fin 68,rhythm j k.val=decide (k.val=stampAt j) := by decide +kernel
  have g := f i ⟨u%68,by omega⟩
  simp only [rhythm,bars,wheel,word,Nat.mod_mod] at g
  exact g

theorem exactTimeRange (i : Fin 12) : 3≤stampAt i ∧ stampAt i≤47 := by
  exact (by decide : ∀j:Fin 12,3≤stampAt j ∧ stampAt j≤47) _

theorem rotation (i : Int) (j : Nat) :
    phase (i+↑j)=phase i+stepBy j := by
  apply Fin.ext;simp only [phase,Fin.add_def,stepBy];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn
