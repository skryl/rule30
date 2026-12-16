import Rule30.PentaTollSwiftBootTrail
import Rule30.PentaTollSwiftRingEntry

/-! Launch from one literal site-220 bit. The sender has a common
west and its first header is open. It emits the bit three times,
resets, and returns a later physical bit from the same site. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Loop
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def wall := Ring.west (supply Send.cards (Send.menu none) 0)
def left (i : Int) :=
  if i< -59 then wall (i+59) else (Eye.center false).testBit (i+59).toNat

def row (b : Bool) (w : List Bool) : Row := fun i =>
  if i<220 then left i
  else if i=220 then b
  else if a : (i-221).toNat<w.length then w[(i-221).toNat] else false

variable (b : Bool) (w : List Bool)

theorem read : row b w 220=b := by simp [row]

theorem isolated (i : Int) : row false w i≠row true w i ↔ i=220 := by
  by_cases l : i=220
  · subst i;rw [read,read];decide
  rw [row,row,if_neg l,if_neg l]
  simp [l]

theorem captured : Ready (run (row b w) 344) Send.cards (Send.menu none) 0 (false,b) := by
  let x := row b w
  have f : Eye.Edge (Fir.view x (-59)) false := by
    intro k l
    rw [Fir.view,show x=row b w from rfl,row,if_pos (by omega),left,if_neg (by omega),
      show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have q := Ring.settle (y:=supply Send.cards (Send.menu none) 0) f (by
    intro i g
    rw [Fir.view,show x=row b w from rfl,row,if_pos (by omega),left,if_pos (by omega),
      show (-59:Int)+i+59=i by omega]
    rfl)
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide,
    show x=row b w from rfl,read] at q
  rw [Ready,face,show openGroup (Send.menu none) 0=true by rfl,cold]
  exact q

theorem sent :
    let x := row b w
    lights (run x 344)=[b,b,b] ∧ run x 344 4=b ∧ run x 139418 4=b ∧ run x 278492 4=b ∧
    Fits (run x 417566) Remote.cards Remote.menu := by
  obtain ⟨u,a,c,d,e⟩ := Send.sends (captured b w)
  rw [←run_add] at c d e
  exact ⟨u,a,c,d,e⟩

theorem cleared (i : Int) (l : i<8) :
    run (row false w) 417566 i=run (row true w) 417566 i :=
  EyeLatch.agreement (sent false w).2.2.2.2 (sent true w).2.2.2.2 i l

def first (x : Row) := run x 834444 220
def second (x : Row) := run x 1251666 220

theorem pickups (x : Row) :
    Remote.first (run x 417566)=first x ∧ Remote.second (run x 417566)=second x := by
  obtain ⟨e,f⟩ := Remote.physical (run x 417566)
  rw [←run_add] at e f
  exact ⟨e,f⟩

theorem heard :
    let x := row b w
    (∀r,r<3 → run x (834788+139074*r) 4=first x ∧ run x (1252010+139074*r) 4=second x) ∧
    run x 904333 (-1)=first x := by
  let x := row b w
  have h := (sent b w).2.2.2.2
  obtain ⟨u,v⟩ := pickups x
  constructor
  · intro r l
    have s := Remote.held h r l
    rw [←run_add,←run_add,show 417566+length*(3+r)=834788+139074*r by unfold length;omega,
      show 417566+length*(6+r)=1252010+139074*r by unfold length;omega] at s
    exact ⟨s.1.trans u,s.2.trans v⟩
  have a := Remote.sent h
  rw [←run_add] at a
  exact a.trans u

theorem path (h : first (row false w)≠first (row true w)) :
    let x := row false w
    let y := row true w
    ∃z : Int,8≤z ∧ z≤417098 ∧ EyeLatch.Trail x y 220 417566 z ∧
      EyeLatch.Trail (run x 417566) (run y 417566) z 416878 220 := by
  rw [first,first,show 834444=417566+416878 by decide,run_add,run_add] at h
  obtain ⟨z,k,q⟩ := EyeLatch.follows h
  obtain ⟨i,g,r⟩ := EyeLatch.follows k
  obtain rfl := (isolated w i).mp g
  have a : ¬z<8 := fun f=>k (cleared w _ f)
  have := EyeLatch.bounds q
  exact ⟨z,by omega,by omega,r,q⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Loop
