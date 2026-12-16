import Rule30.QueueDialCollisionLayout

/-! Work back from the receiver fit on right-bounded moving rows.
Recover both the actual earlier digits and all the intervening
physical rank evolution, including the late contact carrier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
variable (n : Nat) (b : Bool) (u : Nat)

theorem pin (i : Int) (l : anchor n b u≤i) :
    frame (seed n b u) (read n b) i=upperRow n b (i-anchor n b u) := by
  let s := wire n b u
  let z := payload n b
  have a : s.time=read n b := rfl
  have p : -s.tip+(i+↑(read n b))=i-anchor n b u := by
    unfold anchor Wire.home;change -s.tip+_=i-(s.tip-↑s.time);omega
  change run (s.seed z) (read n b) (i+↑(read n b))=_
  rw [←a,s.installed,Wire.board,Copper.place,a,p]
  by_cases h : i=anchor n b u
  · rw [h,Int.sub_self,Wire.line,if_pos rfl];rfl
  exact s.east z _ (by omega)

theorem old (i : Int) (l : anchor n b u≤i) :
    frame (seed n b u) (early b) i=bankRow n b (i-anchor n b u) := by
  have z : Edge.Finite (bankRow n b) := by
    refine ⟨height n b+↑q.width,fun j g => ?_⟩
    rw [top n b _ (by omega)]
    exact q.north _ (by omega)
  let d := -anchor n b u
  rw [show i-anchor n b u=d+i by unfold d;omega]
  change _=Copper.place (bankRow n b) d i
  refine Edge.previous (((wire n b u).finite (payload n b)).frame _) (Copper.Atlas.translated z d)
    (t:=gap n b) ?_ i l
  intro j g
  rw [←Ruler.add,(timeOrder n b).1,Copper.Atlas.shiftFrame,show d+j=j-anchor n b u by unfold d;omega]
  exact pin n b u _ g

theorem headerAbove : 0<header n b u := by
  have a : 0<anchor n b u := (wire n b u).positive
  have := elevated n b
  unfold header;omega

theorem literal (i : Int) (l : header n b u≤i) :
    seed n b u i=q.base (i-header n b u) := by
  let d := -header n b u
  have g : Edge.Finite q.base := ⟨↑q.width,fun j h => q.north j (Int.le_of_lt h)⟩
  rw [show i-header n b u=d+i by unfold d;omega]
  change _=Copper.place q.base d i
  refine Edge.previous ((wire n b u).finite (payload n b)) (Copper.Atlas.translated g d)
    (t:=early b) ?_ i l
  intro j k
  have y : 0<height n b := elevated n b
  have r : anchor n b u+height n b≤j := k
  have v : 0≤d+j := by unfold d header;omega
  change frame (seed n b u) (early b) j=_
  rw [old n b u _ (by omega),top n b _ (by omega),Copper.Atlas.shiftFrame,
    show j-anchor n b u-height n b=d+j by unfold d header;omega]
  exact (q.clock.fixed _ _ v).symm

def clock : Clock where
  x := seed n b u
  d := header n b u
  P := period
  E := age 0 (input b)
  B j := Copper.locate (seed n b u) (header n b u) 0 (period*2^j)
  H i h := by
    let d := -header n b u
    have z (j : Int) (l : header n b u≤j) :
        seed n b u j=Copper.place q.base d j := by
      rw [literal n b u _ l,Copper.place,show d+j=j-header n b u by unfold d;omega]
    rw [Ruler.same z _ _ h,z _ h,Copper.Atlas.shiftFrame,Copper.place]
    exact q.returns _ (by unfold d;omega)
  L j := Copper.found ((wire n b u).source (payload n b))
    (Int.le_of_lt (headerAbove n b u)) (q.dyad j)

theorem table : Binary.Loaded (clock n b u) machine := by
  rw [Binary.Loaded,Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ h
  rw [List.getElem_ofFn]
  change seed n b u (header n b u+↑i)=_
  rw [literal n b u _ (by omega),show header n b u+↑i-header n b u=↑i by omega,
    Copper.GuardFork.Socket.base,if_neg (by omega),show ((↑i:Int)).toNat=i by omega]
  change ((Fast.raw machine)[i]?).getD false=_
  rw [List.getElem?_eq_getElem h];rfl

theorem advance (i : Nat) :
    let c := clock n b u
    let t := strobe b i
    let z := now b i
    Binary.State c z t ∧ Binary.parse c q.width (c.row t) i z.tape=true ∧
      ∃ k,0<k ∧ (∀d,Binary.Move c (Fast.shape machine) (c.row t) d ↔ d=k) ∧
        t+k=strobe b (i+1) ∧ Binary.State c (CTS.next z) (t+k) :=
  Binary.move (table n b u) rfl (infinite b _)

theorem position (j : Nat) (r : Int) (l : 0≤r)
    (g : Rightmost (frame (bankRow n b) (period*2^j)) (bankRow n b) r) :
    (clock n b u).tap j=anchor n b u+r := by
  have h := Ruler.front ((clock n b u).change j) (early b)
  change Rightmost (frame (frame (seed n b u) (period*2^j)) (early b)) _ _ at h
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at h
  apply h.unique
  have f := Copper.Atlas.shiftFlip g (-anchor n b u)
  rw [show r- -anchor n b u=anchor n b u+r by omega] at f
  apply Copper.GuardMeet.transfer f
  intro i k
  rw [old n b u _ (by omega),Copper.place,show -anchor n b u+i=i-anchor n b u by omega]

theorem head : (clock n b u).tap (late n+1)=anchor n b u := by
  rw [←Int.add_zero (anchor n b u)]
  apply position _ _ _ _ _ (by decide)
  rw [←speed]
  exact Copper.GuardMeet.transfer (stage n b).flip (upper _ _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
