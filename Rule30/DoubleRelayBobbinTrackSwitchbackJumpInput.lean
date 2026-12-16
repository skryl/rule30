import Rule30.DoubleRelayBobbinTrackSwitchbackJumpStock

/-! A contact can start at either aperture. It returns the branch
decision even with arbitrary changes from the raw pin eastwards. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def contact (b : Bool) (y : Row) :=
  Direct.install (left b) 798 (cut b) (plate.clock (offset b)) y
def At (x : Row) (b : Bool) (y : Row) := LeftEq (view x (site b)) (contact b y)

theorem read (a : At x b y) :
    Ready (run x (left b)) y (branch b (x (site b))) := by
  let v := x (site b)
  have u : Has (view x (site b)) 0 1 v.toNat := by
    intro j q
    rw [show j=0 by omega,view,Int.natCast_zero,Int.add_zero,Int.add_zero]
    exact (by decide : ∀q : Bool,q.toNat.testBit 0=q) _
  have g : ForwardLoom.B75.Diagonal.tail plate (offset b) (cut b) v
      (span (branch b v)) (code (branch b v)) := by
    cases b
    · exact read5 v
    exact read6 v
  obtain ⟨h,k,w⟩ := g
  have r := Direct.transmit (t:=left b) (w:=798) (z:=cut b) (c:=plate.clock (offset b))
    (width:=1) (input:=v.toNat) (extent:=span (branch b v))
    (output:=code (branch b v)) (x:=view x (site b)) (y:=y) (cert:=k) ⟨a,u⟩ h w
  have e : view (run (view x (site b)) (left b)) (↑(left b)-↑(798:Nat))=run x (left b) := by
    funext j
    rw [Fir.view_run,view,view]
    have := layout b
    congr 1;omega
  rw [e] at r
  exact ⟨r.base,r.word⟩

theorem unique (a : Has x (-↑(left b)) 798 (cut b))
    (g : LeftEq (run x (left b)) y) : At x b y := by
  let z : Row := fun j => if j<site b then contact b y (j-site b) else x j
  have d : At z b y := by
    intro j u
    rw [view]
    dsimp only [z]
    rw [if_pos (by omega),show site b+j-site b=j by omega]
  have := layout b
  have e : ∀j≥(-↑(left b):Int),z j=x j := by
    intro j u
    dsimp only [z]
    split
    next m =>
      rw [contact,Direct.install,if_neg (by omega),a (j-site b+↑(798:Nat)).toNat (by omega)]
      congr 1;omega
    rfl
  have xz : z=x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,u⟩ := exists_rightmost (r:=-↑(left b)) ne (fun k v=>e k (by omega))
    have lt : j< -↑(left b) := Int.lt_of_not_ge (fun v=>u.1 (e _ v))
    apply (u.after (left b)).1
    exact ((read d).base _ (by omega)).trans (g _ (by omega)).symm
  exact xz ▸ d

theorem fresh {z : Row} (a : At x b y) (g : ∀i<site b,z i=x i) : At z b y :=
  fun j l=>(g (site b+j) (by omega)).trans (a j l)

def Open (w : Program) (j : Nat) (x : Row) (b : Bool) :=
  At x b (tape (w j) (wire w (j+1)))

def install (w : Program) (j : Nat) (b : Bool) (east : Row) : Row := fun k=>
  if k<site b then contact b (tape (w j) (wire w (j+1))) (k-site b) else east (k-site b)

variable {w : Program} {j : Nat}

theorem ready (w : Program) (j : Nat) (b : Bool) (east : Row) :
    Open w j (install w j b east) b := by
  intro k h
  rw [view,install,if_pos (by omega),show site b+k-site b=k by omega]

theorem free (w : Program) (j : Nat) (b : Bool) (east : Row) {k : Int} (l : 0≤k) :
    install w j b east (site b+k)=east k := by
  rw [install,if_neg (by omega),show site b+k-site b=k by omega]

theorem shared (a : Open w j x b) (g : Open w j y b) {k : Int} (l : k<site b) :
    x k=y k := by
  have p := (a (k-site b) (by omega)).trans (g (k-site b) (by omega)).symm
  rwa [view,view,show site b+(k-site b)=k by omega] at p

theorem edited (a : Open w j x b) (v : Bool) : Open w j (edit x b v) b :=
  fresh a (fun k l=>if_neg (by omega))


def inputTick (b : Bool) := if b then 12996 else 12974
def entry (b : Bool) := left b+32300
def choice (w : Program) (j : Nat) (x : Row) (b : Bool) :=
  eval (w j) b (x (site b))

theorem openAt (a : Placed w j x (late b)) :
    Open w j (run x (inputTick b)) b := by
  have u := issued a
  have h := layout b
  apply unique
  · rw [show inputTick b=12972+offset b by cases b <;> rfl]
    exact exposed u
  rw [←run_add,show inputTick b+left b=13570 by cases b <;> decide]
  exact (gate u).base

theorem written (a : Open w j x b) :
    Placed w (j+1) (run x (entry b)) (destination (choice w j x b)) := by
  have r := send (read a)
  rw [(logic _).1,←run_add] at r
  exact r

theorem quiet (a : Open w j x b) (dense : Bool) {t : Nat} (l : t<entry b) :
    ¬mark dense x t := by
  have f := frame (read a)
  have g : Blank (run x (entry b)) := (gateFrame (issued (written a))).blank
  by_cases p : t<left b
  · have := layout b
    exact fun z=>Beacon.Long.gap z p (by omega) f.blank
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
  unfold entry at *
  rw [run_add] at g
  rw [mark,Beacon.Long.shift,f.exact g dense (by omega)]
  exact fun e=>(by decide : ∀b v,branch b v≠5) _ _ e.1

end Rule30.TrackChime.Switchback.Fork.Jump
