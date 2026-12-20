import Rule30.GridRevisitPhaseForkWakeSubtractCommand

/-!
Before any request, the register runs forever. One cell on the eastern
periodic tape can release a delayed command. Adjusting this cell is a
choice of initial row, not an extra operation during the computation.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Relay (put)
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

def dormant (c : Bool) (v : Nat) := load (fun _ => false) c v

variable {x : Row} {t : Nat}

private theorem forced (h : Fetch.Idle x (-54395) 475 t) :
    Drive (board x (-54395) 475 52447) 0 t := by
  let y := board x (-54395) 475 52447
  have r : Fetch.Idle y (-54395) 475 t := by
    intro i l
    obtain ⟨w,g,v⟩ := h i l
    refine ⟨w,?_,v⟩
    intro a b
    have s : ∀j, (-54395:Int)≤j → y j=x j := east
    rw [Ruler.same s i _ (by omega)]
    exact g a b
  obtain ⟨p,z,_⟩ := placed x (-54395) 475 52447
  have e := p.quiet r
  have a : LampStop.Octave.Half.Band.Idle (fun i=>Table.drive (603+i)) y (-57656) t := by
    intro i l
    exact (e i l).rephase (q:=18+(603+i)) (by rw [show shift false=10 by rfl];omega)
  have g : Strip y (-57928) 272 (Table.layer 603) := z
  have step (i : Nat) :
      Table.layer (603+i)<2^272 ∧ eff (Table.layer (603+i))=Table.clock (603+i) ∧
      ∀q : Fin 4,eff q.val=Table.drive (603+i) →
      tick (2^272*q.val+Table.layer (603+i))%2^272=Table.layer (603+(i+1)) := by
    rw [←Nat.add_assoc]
    exact Table.stable _
  have b := LampStop.Octave.Half.Band.idle (n:=272) (j:=(-57656))
    (vAt:=fun i=>Table.layer (603+i)) (c:=fun i=>Table.clock (603+i))
    (by decide) step g a
  exact b.2

theorem driver (c : Bool) (v t : Nat) : Drive (dormant c v) 0 t := by
  let x := Xor.machine (fun _=>false) (fun _=>false) (Table.Logic.ops false)
  have h : Fetch.Idle (source (fun _=> false) c) (-27555) 449 t := by
    intro i _
    obtain ⟨b,w,g⟩ := Xor.absent (fun _=>false) (Table.Logic.ops false) (q:=fun _=>false)
      (fun _=>rfl) 5 i
    have e : ∀j,(-27555:Int)≤j → source (fun _=>false) c j=x j := by
      intro j l
      simp only [source,Table.Logic.jobs,Fetch.place,if_pos l]
      rfl
    refine ⟨b,?_,g⟩
    intro r hi
    rw [Ruler.same e i _ (by omega)]
    exact w r hi
  have a := (Fetch.placed x (-27555) 449 (Table.Logic.jobs c)).idle h
  rw [show Fetch.space (Table.Logic.jobs c)=26840 by cases c<;>decide,
      show (Table.Logic.jobs c).length=2 by rfl,show (-27555:Int)-↑(26840:Nat)= -54395 by decide] at a
  exact (forced a).congr (far _ v)

theorem forever (c : Bool) (v n : Nat) :
    Memory (frame (dormant c v) (tickAt n)) (tickAt n) v := by
  have h : Memory (dormant c v) 0 v := loaded _ _
  have g := h.progress (driver c v (tickAt n)) (Nat.le_refl _)
  rwa [Nat.zero_add] at g

theorem replace_forever (c : Bool) (v w n m : Nat) (l : n≤m) :
    let y := set (frame (dormant c v) (tickAt n)) n w
    Memory (frame y (tickAt m-tickAt n)) (tickAt m) w := by
  have g := (forever c v n).edit w
  have e : tickAt n≤tickAt m := by unfold tickAt;omega
  have a := ((driver c v (tickAt m)).tail e).edit n w
  rw [Nat.zero_add] at a
  have z := g.progress a (Nat.le_refl _)
  rwa [Nat.add_sub_of_le e] at z

private theorem right (q : Bits) (c : Bool) (v : Nat) (i : Int) (h : 0≤i) :
    load q c v i=Xor.machine q (fun _=>false) (Table.Logic.ops false) i := by
  rw [load,far _ v _ (by unfold port;omega),east _ (by omega)]
  simp only [source,Table.Logic.jobs,Fetch.place,if_pos (show (-27555:Int)≤i by omega)]

private theorem left (q r : Bits) (c : Bool) (v : Nat) (i : Int) (h : i<0) :
    load q c v i=load r c v i := by
  have e : Xor.machine q (fun _=>false) (Table.Logic.ops false) i=
      Xor.machine r (fun _=>false) (Table.Logic.ops false) i := by
    rw [Xor.machine,Xor.machine,Fork.west _ _ _ _ i h,Fork.west _ _ _ _ i h]
  simp only [load,patch,board,Table.connect,source,Table.Logic.jobs,Fetch.place,e]

theorem pin (k : Nat) (c : Bool) (v : Nat) :
    dormant c v (query 0 (4*k))=true ∧
    put (dormant c v) (query 0 (4*k)) false=program k c v := by
  have q : 0≤query 0 (4*k) := by unfold query home;omega
  constructor
  · rw [dormant,right _ _ _ _ q]
    exact ((Fork.loaded 0 (Xor.stock (Table.Logic.ops false)) (fun _=>false)
      (fun _=>false)).raw (4*k)).1
  have f : Pair.replace (fun _=>false) (4*k) true=Table.Logic.ask k := by
    funext i
    by_cases b : i=4*k <;> simp [Pair.replace,Table.Logic.ask,b]
  have r := request 0 (Xor.stock (Table.Logic.ops false)) (fun _=>false) (fun _=>false) (4*k) true
  rw [f] at r
  funext i
  by_cases h : 0≤i
  · rw [program,dormant,put,right _ _ _ _ h,right _ _ _ _ h]
    exact congrFun r i
  rw [put,if_neg (by omega),program,dormant,left _ (Table.Logic.ask k) c v i (by omega)]

theorem background (c : Bool) (v : Nat) (i : Int) (l : i<ray ∨ home 0 1≤i) :
    dormant c v i=if i<ray then false else
      (record false).testBit ((i-3159).toNat%12226) := by
  rcases l with h|h
  · rw [dormant,load,patch,if_pos h,if_pos h]
  have w : 0≤i := by unfold home at h;omega
  rw [dormant,right _ _ _ _ w,if_neg (by unfold ray;omega)]
  exact Fork.east _ _ _ _ 0 (fun _ _=>⟨rfl,rfl⟩) i h

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Loop
