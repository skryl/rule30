import Rule30.LampStopQuintWakeMeetRun
import Rule30.LampStopQuintWakeActFull

/-!
An independently supplied eastern instruction can generate the
operands for a second, delayed command. Both are present at tick
zero. The proof of exact composition only needs its input footprint
and a moving register on the ordinary orbit.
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
open Act (Op eval)
variable {v k : Nat}

def origin (m : Nat) : Int := 60*↑(m+39:Nat)
def install (m v : Nat) (x : Row) := load (m+38) v x
def finish (m : Nat) := 6840+duration m

structure Generated (x : Row) (m : Nat) (b : Bool) (i : Index) : Prop where
  space : 114≤m
  west : ∀j,j<origin m → x j=stock 0 j
  placed : Live (run x 6840) (start m) b i

theorem time (m : Nat) : date (m+38)=6840+date m := by unfold date;omega

theorem Generated.history (h : Generated x m b i) (l : t<date (m+38)) {a : Nat} (e : a<2) :
    run x t (↑t-↑(date (m+38))+5+↑a)=edge (date (m+38)) t a := by
  by_cases q : t<6840
  · have hm := h.space
    rw [sameWest _ h.west _ _ (by unfold origin date;omega),tileField,
      ←Beat.Switch.runBlank,←run_add,Beat.Switch.runBlank,edge,if_pos (by unfold date;omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  rw [time] at l ⊢
  have z := Meet.history h.placed.pair (t:=u) (by unfold date at *;omega) e
  rw [show 180*(m+1)=date m by rfl] at z
  rw [run_add,show ((↑(6840+u:Nat):Int)-↑(6840+date m:Nat))=↑u-↑(date m) by omega,z]
  change edge (date m) u a=edge _ _ _
  unfold edge
  simp only [show 6840+u+6≤6840+date m ↔ u+6≤date m by omega,
    show 6840+u+180-(6840+date m)=u+180-date m by omega,
    show ((↑(6840+u:Nat):Int)-↑(6840+date m:Nat))=↑u-↑(date m) by omega]
  have w : Beat.Switch.word (4+(6840+u))=Beat.Switch.word (4+u) := by
    rw [←Beat.Switch.cycle (4+(6840+u)),←Beat.Switch.cycle (4+u),
      show (4+(6840+u))%12=(4+u)%12 by omega]
  rw [Beat.Switch.field,Beat.Switch.field,w]

theorem Generated.boundary (h : Generated x m b i) (v : Nat) (l : t<date (m+38)) :
    Strip (frame (install m v x) t) (5-↑(date (m+38))) 2 (drive (date (m+38)) t) := by
  intro k e
  rw [frame,install,load,front (by omega),
    show 5-↑(date (m+38))+↑k+(↑t:Int)=↑t-↑(date (m+38))+5+↑k by omega,h.history l e,drive]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem Generated.join (h : Generated x m b i) (v : Nat) :
    run (install m v x) (date (m+38))=run (load m v (run x 6840)) (date m) := by
  rw [load,separate h.placed.pair]
  funext j
  split
  · rename_i l
    have z := realized (t:=0) (j:=5) (d:=date (m+38)) (x:=install m v x)
        (c:=drive (date (m+38))) (y:=target v) (fun i l => if_pos l) (fun k l => by
          rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact h.boundary v l) j l
    rwa [Nat.zero_add] at z
  rw [install,load,front (by omega),←run_add,time]

theorem Generated.next (h : Generated x m b i) (g : Op) :
    Pair (run (install m (plate g) x) (finish m)) (-480) (first g b) (second g b (lo i)) := by
  rw [show finish m=date (m+38)+1440 by unfold finish duration;rw [time];omega,
    run_add,h.join,←run_add]
  exact result h.placed g

theorem Generated.port (h : Generated x m b i) (g : Op) (l : 5*finish m+16≤60*k) :
    Ready (place k (install m (plate g) x)) (finish m) k (first g b) (second g b (lo i)) := by
  refine ⟨?_,l,by unfold finish duration date;omega⟩
  rw [move]
  exact movePair (h.next g) k

end Rule30.LampStop.Quint.Wake.Meet
