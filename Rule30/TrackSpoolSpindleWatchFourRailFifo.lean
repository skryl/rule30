import Rule30.TrackSpoolSpindleWatchFourRailDelayCause

/-!
A seven-state aperture for the empty word, the two one-bit words,
and all four two-bit words. The head and tail are ordinary single
sites. Another site is low precisely when two bits are present.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
open HiddenTile (Strip)
open StripPlan (Part)
open Quotient.Delay.Select (advance steps)
set_option maxRecDepth 56000
set_option maxHeartbeats 90000000
set_option Elab.async false

abbrev Q := Fin 7
abbrev Gate := Fin 6
abbrev Map := Q → Q

def word : Q → Nat
  | 0 => 0x1800
  | 1 => 0x5800
  | 2 => 0x5300
  | 3 => 0x4c00
  | 4 => 0x6c00
  | 5 => 0x0600
  | _ => 0x6b00

def tape : Q → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [false,false]
  | 4 => [false,true]
  | 5 => [true,false]
  | _ => [true,true]

def gate : Gate → Part
  | 0 => ⟨26,15,0x82f065,by decide,by decide⟩
  | 1 => ⟨30,18,0x385bf9ea,by decide,by decide⟩
  | 2 => ⟨34,21,0x24bd5c77d,by decide,by decide⟩
  | 3 => ⟨34,21,0x7fe0dc8a,by decide,by decide⟩
  | 4 => ⟨30,18,0x24b0c39a,by decide,by decide⟩
  | _ => ⟨24,14,0xe30c5e,by decide,by decide⟩

def lookup (m : Nat) (q : Q) : Q := ⟨(m >>> (3*q.val))%8%7,Nat.mod_lt _ (by decide)⟩
def action : Gate → Map
  | 0 => lookup 0xab981
  | 1 => lookup 0x1ab888
  | 2 => lookup 0xac788
  | 3 => lookup 0x142ccc
  | 4 => lookup 0x1ac689
  | _ => lookup 0x1ac688

def Port (x : Row) (j : Int) (q : Q) := Strip x j 15 (word q)
def extra (p : Gate) := 2*(gate p).ticks-(gate p).width

theorem facts :
    (∀q : Q,word q<32768 ∧ word q%256=0 ∧
      (word q).testBit 9=((tape q)[0]?.getD false) ∧
      (word q).testBit 13=((tape q)[1]?.getD false) ∧
      ((word q).testBit 12=false ↔ (tape q).length=2) ∧
      ((word q).testBit 9=false ∧ (word q).testBit 14=false ↔ tape q=[])) ∧
    (∀p : Gate,extra p≤8 ∧ (gate p).width≤34 ∧ (gate p).ticks≤21) ∧
    (∀q : Q,action 0 (action 0 q)=q) := by
  decide +kernel

theorem rule : ∀p : Gate,∀q : Q,∀u : Fin (2^extra p),
    let g := gate p
    advance (2^g.width*(32768*u.val+word q)+g.code) g.ticks%32768=word (action p q) := by
  decide +kernel

variable {x : Row} {j : Int} {q : Q} {p : Gate} {ps : List Part}

theorem Port.read (h : Port x j q) :
    x (j+9)=((tape q)[0]?.getD false) ∧ x (j+13)=((tape q)[1]?.getD false) ∧
    (x (j+12)=false ↔ (tape q).length=2) ∧
    (x (j+9)=false ∧ x (j+14)=false ↔ tape q=[]) := by
  have a : x (j+9)=(word q).testBit 9 := h 9 (by decide)
  have b : x (j+12)=(word q).testBit 12 := h 12 (by decide)
  have c : x (j+13)=(word q).testBit 13 := h 13 (by decide)
  have d : x (j+14)=(word q).testBit 14 := h 14 (by decide)
  rw [a,b,c,d]
  exact (facts.1 q).2.2

theorem Port.clear (h : Port x j q) (i : Nat) (l : i<8) : x (j+↑i)=false := by
  rw [h _ (by omega)]
  have z := congrArg (fun m : Nat => m.testBit i) (facts.1 q).2.1
  change (word q%2^8).testBit i=(0:Nat).testBit i at z
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at z
  exact z.trans (by simp)

theorem tick (h : Port x j q) (s : StripPlan.Ready x j (gate p::ps)) :
    Port (frame x (gate p).ticks) (j-↑(gate p).width) (action p q) ∧
    StripPlan.Ready (frame x (gate p).ticks) (j-↑(gate p).width) ps := by
  obtain ⟨u,v⟩ := Burst.room h (facts.1 q).1 (extra p)
  have y := HiddenTile.Pace.join s.first v (gate p).bound
  have d := (gate p).fit
  have b := (facts.2.1 p).1
  unfold extra at b
  refine ⟨(steps y (gate p).ticks).trim (by unfold extra;omega) (rule p q u),s.again ?_⟩
  intro i l
  exact h.clear i (by omega)

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
