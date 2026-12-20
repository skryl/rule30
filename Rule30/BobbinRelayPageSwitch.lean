import Rule30.BobbinRelayPageSource

/-!
A single raw address site during every undecided swap. Replacing it
on a diagnostic copy sends the ordinary packet down either selected
continuation without changing the remainder of the western program.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages.Switch
open HiddenTile
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Fir (view)
open HiddenTile.Ivy.Bud (check Stored)
open Recurrent (frame frame_add)
open Two.Feedback.Control.Dense (Steps)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

def routeIn : Code := [0,0,2,2,2,2,2]
def routeOut := (operations (control Pages.swap)).drop 8
def digit (r : Bool) : Phase := if r then 1 else 5
def switch (x : Row) (r : Bool) := Hub.replace (run x 59462) 4653 (!r)
def arrived (r : Bool) := Holly.entry (arrive (label (store r false)))
private def transfer (r : Bool) := (Holly.data (digit r)) ^^^ 8
private def path (r : Bool) : Steps := [(if r then 11 else 10,if r then "31333" else "33133")]

theorem split : operations (control Pages.swap)=routeIn++[0]++routeOut := by
  have h : (operations (control Pages.swap)).take 8=routeIn++[0] := by decide +kernel
  rw [routeOut,←h,List.take_append_drop]

theorem costOut : cost routeOut=774 := by
  have h := operations.cost (control Pages.swap)
  rw [split,cost.add,show cost (routeIn++[0])=18 by rfl] at h
  omega

theorem phase (r : Bool) : Holly.apply routeIn (arrived r)=digit r := by cases r <;> rfl

theorem target (r : Bool) :
    Holly.apply routeOut (act 0 (digit r))=Holly.entry (store (!r) false) := by
  have h := operations.result (control Pages.swap) (arrive (label (store r false)))
  rw [split,Holly.apply.add,Holly.apply.add,←arrived,phase,Home.control,Home.restored,Pages.pair] at h
  exact h

variable {x y : Row} {r : Bool}

theorem meeting (g : Cycle x (store r false) Pages.swap y) :
    Held (view (run x 59462) 4650) (load [0] (load routeOut y)) (digit r) := by
  have h : Packet (view (run x 59241) 4752) (write (control Pages.swap) y)
      (arrive (label (store r false))) :=
    Flight.read (n:=5752) (f:=Pages.swap) (y:=y) (x:=x) (i:=store r false) ⟨by decide,g⟩
  rw [Packet,write,split,load.add,load.add,←arrived] at h
  have u := Held.step (a:=routeIn) (y:=load [0] (load routeOut y)) h
  have e : frame (view (run x 59241) 4752) 17=view (run x 59462) 4650 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [show cost routeIn=17 by rfl,phase,e] at u
  exact u

theorem raw (g : Cycle x (store r false) Pages.swap y) : run x 59462 4653=(!r) := by
  have h := (meeting g).word 3 (by cases r <;> decide)
  exact h.symm.trans (by cases r <;> decide)

theorem identity (g : Cycle x (store r false) Pages.swap y) :
    switch x r=run x 59462 := by
  funext j
  rw [switch,Hub.replace]
  split
  · subst j;exact (raw g).symm
  rfl

theorem change (g : Cycle x (store r false) Pages.swap y) (j : Int) :
    switch x (!r) j≠run x 59462 j ↔ j=4653 := by
  rw [←identity g]
  simp only [switch,Hub.replace]
  split <;> cases r <;> simp_all

private theorem changed (g : Cycle x (store r false) Pages.swap y) :
    Stored (view (switch x (!r)) 4650) (load [0] (load routeOut y)) 10 (transfer r) := by
  have h := meeting g
  refine ⟨?_,?_⟩
  · intro j l
    rw [view,switch,Hub.replace,if_neg (by omega)]
    exact h.base j l
  have z : ∀j : Fin 10,(transfer r).testBit j.val=
      (if j.val=3 then r else (Holly.data (digit r)).testBit j.val) := by
    cases r <;> decide +kernel
  intro j l
  have h' := h.word j (by cases r <;> exact l)
  rw [z ⟨j,l⟩,h',view,view,switch,Hub.replace]
  simp [show (4650:Int)+↑j=4653 ↔ j=3 by omega]

private theorem redirect (g : Cycle x (store r false) Pages.swap y) :
    Held (frame (view (switch x (!r)) 4650) 1) (load routeOut y) (act 0 (digit (!r))) := by
  have a : Ivy.Bud.check (Holly.width (act 0 (digit (!r)))) (Holly.data (act 0 (digit (!r))))
      (cmds 0) (path r) 10 (transfer r)=true := by cases r <;> decide +kernel
  exact route (y:=load routeOut y) (Holly.safe 0) (changed g) a

theorem resume (g : Cycle x (store r false) Pages.swap y) (b : Bool) :
    Packet (run (switch x b) 10075) y (store (!b) false) := by
  by_cases h : b=r
  · subst b
    rw [identity g,←run_add,←Pages.pair]
    exact returned (f:=Pages.swap) g
  have e : b=(!r) := by cases r <;> cases b <;> simp_all
  rw [e]
  have z := Held.step (a:=routeOut) (y:=y) (redirect g)
  rw [costOut,target,←frame_add] at z
  have a : frame (view (switch x (!r)) 4650) (1+774)=run (switch x (!r)) 10075 := by
    funext j;rw [frame,HiddenTile.Fir.view_run,view]
    congr 1 <;> omega
  rwa [a] at z

end Rule30.ForwardLoom.Bobbin.Relay.Pages.Switch
