import Rule30.LampStopQuintWakeSignal
import Rule30.GridRevisitClockRailBeatGate

/-!
A pair approaches an interaction point after any number of double
visits. Its last five ticks have a nontrivial but shared boundary
history. A single preparatory word works for all incoming registers.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}

theorem tileField : stock 0=Beat.Switch.field 4 := by
  have g : ∀j : Fin 60,tile.testBit j.val=
      (Beat.Switch.word 4).testBit ((84-j.val)%60) := by decide +kernel
  funext j
  rw [stock,Int.sub_zero,Beat.Switch.field,
    show ((24-j)%60).toNat=(84-(j%60).toNat)%60 by omega]
  exact g ⟨(j%60).toNat,by omega⟩

theorem approach (h : Pair x (60*m) b c) (l : t≤180*m) (e : j≤0) :
    run x t j=Beat.Switch.field (4+t) j := by
  rw [←Beat.Switch.runBlank,run_add,Beat.Switch.runBlank,←tileField]
  induction t generalizing j with
  | zero =>
    by_cases w : j=0
    · rw [w,h.quiet (by omega),silentBeat]
    let u := (60*m-1-j).toNat/60
    let k := (j-60*m+60*(↑u+1)).toNat
    have a : k<60 := by unfold k u;omega
    have f := h.1 u k a
    rw [show 60*↑m-60*(↑u+1)+(↑k:Int)=j by unfold k u at *;omega] at f
    rw [run,run,stock,f,show ((j-0)%60).toNat=k by unfold k u;omega]
  | succ t ih =>
    by_cases w : j=0
    · rw [w,h.quiet (by omega),silentBeat]
    rw [run,run,step,step,ih (by omega) (j:=j-1) (by omega),
      ih (by omega) (j:=j) e,ih (by omega) (j:=j+1) (by omega)]

def late (u a : Nat) := (layer (western (mark false false) 4) u).testBit (5+a)

theorem lastFive (h : Pair x 60 b c) {u a : Nat} (l : 175≤u) (q : u<180) (e : a<2) :
    run x u (↑u-180+5+↑a)=late u a := by
  have f : ∀b c,∀r : Fin 5,∀j : Fin 2,
      (layer (western (mark b c) 4) (r.val+175)).testBit (5+j.val)=late (r.val+175) j.val := by
    decide +kernel
  have v : 125≤span b c := (by decide +kernel : ∀b c,125≤span b c) b c
  have g := (Patch.cover h 4).2
  rw [show (↑u-180+5+(↑a:Int))=60-60*↑(4:Nat)+↑(u+5+a:Nat) by omega,
    g.read (t:=u) (d:=u+5+a) (by omega) (by omega),show u+5+a-u=5+a by omega]
  have w := f b c ⟨u-175,by omega⟩ ⟨a,e⟩
  dsimp only at w
  rwa [Nat.sub_add_cancel l] at w

def edge (r t a : Nat) :=
  if t+6≤r then Beat.Switch.field (4+t) (↑t-↑r+5+↑a) else late (t+180-r) a
def drive (r t : Nat) := (edge r t 0).toNat+2*(edge r t 1).toNat

theorem history (h : Pair x (60*(↑m+1)) b c) (l : t<180*(m+1)) {a : Nat} (e : a<2) :
    run x t (↑t-↑(180*(m+1):Nat)+5+↑a)=edge (180*(m+1)) t a := by
  rw [edge]
  split
  · rw [show 60*((↑m:Int)+1)=60*↑(m+1:Nat) by omega] at h
    exact approach h (by omega) (by omega)
  have f := h.visit (2*m)
  rw [show 90*(2*m)=180*m by omega,
    show 60*((↑m:Int)+1)-30*↑(2*m:Nat)=60 by omega] at f
  have g := lastFive (u:=t-180*m) f (by omega) (by omega) e
  rwa [←run_add,show 180*m+(t-180*m)=t by omega,
    show (↑(t-180*m:Nat):Int)-180=↑t-↑(180*(m+1):Nat) by omega,
    show t-180*m=t+180-180*(m+1) by omega] at g

end Rule30.LampStop.Quint.Wake.Meet
