import Rule30.PentaTollSwiftBootEast

/-! Three stationary slots per sweep. Every sweep opens the same
physical pickup, without a protected reset or an intervening menu
bit. A pickup is held three times. One designated lamp (or three
in the tripling version) reports exactly its value. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
open Attach (East Closed)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def cards (trip : Bool) : Program := fun j =>
  if j%3=0 then ⟨if trip then .triple else .oneLow,false,true⟩ else ⟨.stop,false,false⟩
def menu : Menu := fun _ => none
def west (trip : Bool) := supply (cards trip) menu 0
def rig (trip : Bool) := Attach.rig (west trip) 417222
def seen (x : Row) (k : Nat) := run x (417222*k) 220
def frame (x : Row) (j : Nat) := run x (344+length*j)
def Armed (trip : Bool) (x : Row) := Ready (run x 344) (cards trip) menu 0 (false,x 220)

theorem periodic (trip : Bool) (n : Nat) : supply (cards trip) menu (3*n)=west trip := by
  apply sameSupply (by omega)
  · intro i
    rw [cards,cards,show (3*n+i)%3=(0+i)%3 by omega]
  intro i
  rfl

theorem step (trip : Bool) (x : Row) (j : Nat) :
    update (frame x j) (cards trip) menu j (false,seen x (j/3))=(false,seen x ((j+1)/3)) := by
  have e : (cards trip j).next (false,seen x (j/3))=false := by
    rw [cards]
    split <;> simp [Card.next]
  rw [update,e]
  have g : take menu j=true ↔ j%3=2 := by
    simp only [take,openGroup,fresh,menu,Bool.and_eq_true,decide_eq_true_eq]
    simp;omega
  by_cases a : j%3=2
  · rw [if_pos (g.mpr a),new,frame,←run_add,
      show 344+length*j+138730=417222*((j+1)/3) by unfold length;omega]
    rfl
  rw [if_neg (fun h=>a (g.mp h)),show (j+1)/3=j/3 by omega]
  rfl

variable {trip : Bool} {x : Row}

theorem live (e : Armed trip x) (j : Nat) :
    Ready (frame x j) (cards trip) menu j (false,seen x (j/3)) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    have f := (effect (p:=cards trip) (s:=menu) (j:=j) (a:=(false,seen x (j/3))) ih.installed).restored
    rw [step,frame,←run_add] at f
    rw [frame,Nat.mul_succ,←Nat.add_assoc]
    exact f

theorem register (e : Armed trip x) (j : Nat) : frame x j 4=seen x (j/3) :=
  ((live e j).data 4 (by decide)).symm.trans (reads _ _ _)

theorem lamps (e : Armed trip x) (j : Nat) :
    lights (frame x j)=if j%3=0 then [trip && seen x (j/3),trip && seen x (j/3),seen x (j/3)]
      else [false,false,false] := by
  rw [(effect (p:=cards trip) (s:=menu) (j:=j) (a:=(false,seen x (j/3))) (live e j).installed).output]
  by_cases a : j%3=0
  · rw [cards,if_pos a,if_pos a]
    cases trip <;> cases seen x (j/3) <;> rfl
  rw [cards,if_neg a,if_neg a]
  rfl

theorem arm (trip : Bool) (u : East) : Armed trip (Attach.board (west trip) false u) := by
  rw [Armed,show Attach.board (west trip) false u 220=u 0 by rfl]
  exact Attach.arm (cards trip) menu rfl false u

theorem closed (trip : Bool) : Closed (west trip) 417222 := by
  apply Attach.all
  intro u
  have t : supply (cards trip) menu (2+1)=west trip := periodic trip 1
  have r (b : Bool) : (cards trip 2).next (false,b)=false := by cases b <;> rfl
  exact Attach.closes (live (arm trip u) 2) (by rfl) t (r _) (by decide)

theorem restored (trip : Bool) : Attach.Restored (west trip) 417222 := by
  refine ⟨by decide,?_⟩
  intro i l
  rw [←Attach.encode]
  have e := arm trip (Attach.input false [])
  have t := (live e 3).base i l
  have k : supply (cards trip) menu 3=west trip := periodic trip 1
  rw [k] at t
  exact t.trans (e.base i l).symm

theorem installed (trip b : Bool) (w : List Bool) :
    (rig trip).row (b::w)=Attach.board (west trip) false (Attach.input b w) := by
  rw [Attach.encode]
  exact (restored trip).installed b w

theorem western (trip b c : Bool) (w v : List Bool) (n m : Nat) (i : Int) (l : i<220) :
    run ((rig trip).row (b::w)) (417222*n) i=run ((rig trip).row (c::v)) (417222*m) i := by
  rw [installed,installed]
  exact (closed trip).repeat _ _ n m i l

theorem eastern (trip b : Bool) (w : List Bool) (n : Nat) :
    seen ((rig trip).row (b::w)) n=Attach.iterate (west trip) 417222 (Attach.input b w) n 0 := by
  rw [installed]
  exact (closed trip).sample _ n 0

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
