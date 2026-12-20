import Rule30.GridRevisitPhaseWheelFixed

/-!
At a fixed time two adjacent ordinary cells contain the two register
bits, complemented. The same read works during programmed slots and
on every return of the common terminal stock.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Raw
open HiddenFollow.Phase (eff pair)
open HiddenTile (Strip tick)
open HiddenTile.Fir (view)
open Ruler (frame)
open Packet (Has)
open Plan.Packed (join)

def value (i : Fin 4) := (!i.val.testBit 1).toNat+2*(!i.val.testBit 0).toNat
def Shows (x : Row) (j : Int) (i : Fin 4) :=
  run x 35 (j+33)=(!i.val.testBit 1) ∧ run x 35 (j+34)=(!i.val.testBit 0)
def Ready (x : Row) (j : Int) (i : Fin 4) := Edge x j .a i ∧ Strip x (j-2) 2 3
def pairAt : Nat → Nat
  | 0 => 3
  | t+1 => tick (4*pair (30+t)+pairAt t)%4

def proof : Fin 4 → Nat
  | 0 => 0x1090108080101080821032103210321031000010000002100208800180088001000024402440244024408000000000100210000002000000000240800080044000000000508000805080000016001600160016008c000c200c000c20070307030703070304101010800010108012121202021212020525252525252525220404240002042400032103010321030102e4c2e4c2e4c2e4c10242024200420240000c840c8004848c814185418cc101018c31b5e115f1b5e115cd24af20ad24af20a9e792a512e792a51220a2a4b220a2a4b224470063224500232073e952a973e952a9105152595051525952a380b1912280919039f5b955b9f5b9558838b92cb838b92cb951c158c9914048c91cfafcaafcfafcaae79f5f975f9f5f975cfbebfaebfbebfaeb9
  | 1 => 0x4c444c444c444c448010101200101010000600222204002220a602a4022600a4020626a626a626a626aa8202920082021200322a322a322a322a1270661062706610620606030606060306662046206600022041119911991199119a40404840804000400048808888408488004e0886084e08860884848c0080840c008190919091909190950101010801000008203101110021001000043024100421241050415849104048491c9abc8abc9abc8aa79f5b955b9f5b9558838b92cb838b92cb951c158c9914048c91cfafcaafcfafcaae79f5f975f9f5f975cfbebfaebfbebfaeb9
  | 2 => 0x7bebfaebfbebfaeb9
  | 3 => 0x0

def accepts (i : Fin 4) :=
  let n := Lane.a.offset i
  let s := Lane.a.state i
  if 35<n then decide (pairAt 35=value i)
  else TagRelay.Sixteen.Ending.check 2 (value i) (35-n) (2+s.width)
    (join 1 2 (pairAt n) s.code) 0xffffffffffffffff (proof i)

theorem flight : ∀i,accepts i=true := by decide +kernel
theorem stable : ∀t : Fin 35,
    pairAt t.val<4 ∧ ∀r : Fin 4,eff r.val=pair (30+t.val) →
      tick (4*r.val+pairAt t.val)%4=pairAt (t.val+1) := by decide +kernel

variable {x : Row} {j : Int} {i : Fin 4}

theorem Ready.wait (h : Ready x j i) (k : Nat) (u : k≤35) (l : k≤Lane.a.offset i) :
    Strip (frame x k) (j-2) 2 (pairAt k) := by
  induction k with
  | zero => rw [Ruler.origin];exact h.2
  | succ k ih =>
    obtain ⟨r,a,b⟩ := (h.1.1 k (by omega)).small
    have g := stable ⟨k,by omega⟩
    have w := HiddenTile.Pace.join (l:=2) (ih (by omega) (by omega)) a g.1
    exact w.next.trim (by decide) (g.2 r b)

theorem Ready.pair (h : Ready x j i) : Strip (frame x 35) (j-2) 2 (value i) := by
  have a := flight i
  unfold accepts at a
  dsimp only at a
  split at a
  · rw [decide_eq_true_eq] at a
    rw [←a]
    exact h.wait _ (by omega) (by omega)
  let t := Lane.a.offset i
  let s := Lane.a.state i
  let y := frame x t
  have f : Has (view y (j-2)) 0 2 (pairAt t) := by
    intro k l
    rw [view,Int.zero_add]
    exact (h.wait t (by unfold t;omega) (Nat.le_refl _) k l).symm
  have g : Has (view y (j-2)) (0+↑(2:Nat)) s.width s.code := by
    intro k l
    rw [view,show j-2+(0+↑(2:Nat)+↑k)=j+↑k by omega]
    exact (h.1.2.1 k l).symm
  have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance a).1
  rw [HiddenFollow.Phase.Tap.plane,show y=frame x t by rfl,←Ruler.add,
    show t+(35-Lane.a.offset i)=35 by unfold t;omega] at z
  intro k l
  have w := z k l
  rw [view,Int.zero_add] at w
  exact w.symm

theorem Ready.shows (h : Ready x j i) : Shows x j i := by
  have e := (by decide : ∀i,(value i).testBit 0=(!i.val.testBit 1) ∧
    (value i).testBit 1=(!i.val.testBit 0)) i
  have a := h.pair 0 (by decide)
  have b := h.pair 1 (by decide)
  rw [frame,show j-2+↑(0:Nat)+↑(35:Nat)=j+33 by omega,e.1] at a
  rw [frame,show j-2+↑(1:Nat)+↑(35:Nat)=j+34 by omega,e.2] at b
  exact ⟨a,b⟩

theorem held (h : Hold.Held x j i) : Ready x j i := by
  refine ⟨h.1,?_⟩
  intro k l
  rw [h.2 _ (by omega),Hold.idle,if_pos (by omega),show (j-1-(j-2+↑k)).toNat=1-k by omega]
  exact (by decide +kernel : ∀k : Fin 2,
    HiddenFollow.Phase.Tap.background 30 (1-k.val)=(3:Nat).testBit k.val) ⟨k,l⟩

theorem ongoing (i : Fin 4) (v : List Op) (k : Nat) :
    Shows (run (Hold.row i v) (2647*v.length+1776*k))
      (-(935*↑v.length)-612*↑k) (execute v i) :=
  (held (Hold.infinite i v k)).shows

theorem active {op : Op} {w : Row} (a : Edge x j .a i)
    (h : ∀r,r<j → x r=block op j w r) : Ready x j i := by
  refine ⟨a,?_⟩
  intro k l
  rw [h _ (by omega),block,placePart,load,if_neg (by omega),
    show (j-2+↑k-(j-1194)).toNat=1192+k by omega]
  exact (by decide +kernel : ∀k : Fin 2,
    (plate .first).testBit (1192+k.val)=(3:Nat).testBit k.val) ⟨k,l⟩

theorem before (i : Fin 4) (u v : List Op) :
    Ready (run (Hold.row i (u++v)) (2647*u.length)) (-(935*↑u.length)) (execute u i) := by
  cases v with
  | nil =>
    rw [List.append_nil]
    exact held (Hold.entered i u)
  | cons op v =>
    obtain ⟨a,b⟩ := starts (Hold.program (u++op::v)) 0 i
    conv at b => intro r l; rhs; rw [Hold.program,tape_append]
    obtain ⟨e,s⟩ := flow a b
    rw [Int.zero_sub] at e s
    simp only [tape] at s
    exact active e s

theorem every (i : Fin 4) (u v : List Op) :
    let x := Hold.row i (u++v)
    let t := 2647*u.length+35
    let j := (33:Int)-935*↑u.length
    run x t j=(!(execute u i).val.testBit 1) ∧
    run x t (j+1)=(!(execute u i).val.testBit 0) := by
  dsimp only
  rw [run_add,show 33-935*↑u.length+1= -(935*↑u.length)+34 by omega,
    show 33-935*↑u.length= -(935*↑u.length)+33 by omega]
  exact (before i u v).shows

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Raw
