import Rule30.HiddenTileSprucePass

/-! Literal input on a finite patch. Both raw readers work after
the same initial placement on the same orbit. -/
namespace Rule30.HiddenTile.Spruce
open Restart (Past base Bits)
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)

def stripe (i : Int) := decide (i%2=0)
def board (w : Bits) := Pine.source true (w.head?.getD false) (push 1 1834 stripe)
def code := Restart.install (fun _ => 6610) (fun _ => 4340) board
def load (b : Bool) := code.row [b]

theorem before {y : Row} {j h : Int} (n : Nat) (g : Past y h) (l : h≤j-↑n) :
    Past (push j n y) (h-4*↑n) := by
  induction n generalizing h y with
  | zero =>
    rw [push,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact g
  | succ n ih =>
    rw [push,show h-4*↑(n+1)=h-4-4*↑n by omega]
    exact ih (Pine.beforePut _ g (by omega)) (by omega)

theorem west (w : Bits) : Past (board w) (base 6610) := by
  have q := before (y:=stripe) (j:=1) (h:= -1834) 1834 (fun _ _ => rfl) (by decide)
  have p : Past (Fir.tail 0 (push 1 1834 stripe)) (-9178) := by
    intro i hi
    rw [Fir.tail,if_pos (by omega)]
    exact q.underneath (j:=0+1) (by decide) (fun _ => 1) 2 i hi
  intro i hi
  rw [board,Pine.source,if_pos (by unfold base at hi;omega)]
  exact p.underneath (j:=0) (by decide) Pine.clock 4321 i hi

theorem installed (b : Bool) : Start (load b) b stripe :=
  Restart.installed (size:=fun _ => 6610) (endAt:=fun _ => 4340)
    (row:=board) (w:=[b]) (west _)

theorem single : Mast.flip (load false) 66=load true := by
  funext i
  rw [Mast.flip]
  by_cases h : i<4340
  · rw [installed false i h,installed true i h,Pine.source,Pine.source]
    by_cases u : i< -4321
    · rw [if_pos u,if_pos u,if_neg (by omega)]
    rw [if_neg u,if_neg u]
    by_cases e : i<1665
    · rw [Pine.low _ _ _ e,Pine.low _ _ _ e]
      exact congrFun (Mast.oneBit false false) _
    rw [if_neg (by omega),Pine.high _ _ _ (by omega),Pine.high _ _ _ (by omega)]
  have r (b : Bool) : load b i=Station.code.right.read (i-4340).toNat :=
    Register.abovePatch (fun _ => 6610) (fun _ => 4340) board [b] i (by change 4340≤i;omega) (by change (0:Int)≤4340;decide)
  rw [if_neg (by omega),r,r]

theorem size (b : Bool) :
    code.start [b]= -26462 ∧ (code.data [b]).length=30802 := by
  simp only [code,Restart.install,List.length_ofFn]
  decide

theorem encoded (b : Bool) :
    (∃ t,reader.RawMove [1,0] (frame (second (load b)) 0) t ∧
      reader.Mark 2 1 (frame (second (load b)) (2*t))) ↔
        Halts CTS.next Mast.target.marked (CTS.initial Mast.program [false,b]) := by
  have e := (installed b).same
  dsimp only at e
  rw [←e,Pine.Ready.mark (installed b)]
  constructor
  · intro h
    exact ⟨2,(Mast.marks false b 2).mpr ⟨rfl,h⟩⟩
  rintro ⟨i,h⟩
  exact ((Mast.marks false b i).mp h).2

end Rule30.HiddenTile.Spruce
