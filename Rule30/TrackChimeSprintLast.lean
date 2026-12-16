import Rule30.TrackChimeSprintContact

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! Identify the stationary launch immediately before either end
command. Its stock supplies a check on simultaneous installation. -/

def finalSpin (j : Nat) := if j=0 then 11 else 1
def prior (j : Nat) : List Nat := if j=0 then [] else [0,0,0,0,1,0,0,8]
def debt (j : Nat) := if j=0 then 3906 else 3046

variable {x y : Row} {b : Bool} {t d j : Nat}

theorem lastTurns (s : j<2) :
    (finish j).turns=prior j++[finalSpin j] ∧
    debt j+13732=period (finalSpin j) := by
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide +kernel

theorem part (h : Hop) {ks : List Nat} {k : Nat} (e : h.turns=ks++[k])
    (g : Courier.Port x (load h y) b) :
    ∃i,Ready (view (run x (ticks h-period k)) (-↑(width h))) (issue k y) i := by
  rw [load,e,List.map_append,Sequence.lay_append] at g
  have a := Courier.approach (y:=aim h (Sequence.lay (ks.map command) (issue k y))) g
  have v := Sequence.perform (ks:=ks) (y:=issue k y) (skew h a)
  have z : run (view (run (view (run x 482) (-160)) (3782+10*h.lane+16*h.spins))
      (↑h.lane-1291-7*↑h.spins)) (duration ks)=
      view (run x (ticks h-period k)) (-↑(width h)) := by
    funext j
    rw [Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,
      view,view,ticks,width,view,e,duration_append,duration_cons,show duration []=0 by rfl]
    have := h.left
    congr 1 <;> omega
  rw [z] at v
  exact ⟨_,v⟩

theorem final (l : D*D≤d) (s : j<2) (g : Courier.Port x (west d j y) b) :
    ∃i,Ready (view (run x (elapsed d j-period (finalSpin j))) (-↑d))
      (issue (finalSpin j) y) i := by
  have a := ship (n:=trim d) (y:=prepare far (rest d) (load (finish j) y)) near g
  have u := ship far a
  obtain ⟨i,v⟩ := part (finish j) (lastTurns s).1 u
  refine ⟨i,?_⟩
  have e : view (run (trip far (trip near x (trim d)) (rest d))
      (ticks (finish j)-period (finalSpin j))) (-↑(width (finish j)))=
      view (run x (elapsed d j-period (finalSpin j))) (-↑d) := by
    funext k
    obtain ⟨f,p,h,w,_⟩ := geometry
    obtain ⟨q,r⟩ := endTime s
    rw [trip,trip,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,←run_add,
      view,view,view,view,f,p,h,w,q,r]
    have z := budget d l
    have c : period (finalSpin j)≤Q := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> decide
    unfold elapsed D Q at *
    have eq {u v : Nat} {a b : Int} (e : u=v) (p : a=b) : run x u a=run x v b :=
      by rw [e,p]
    apply eq <;> omega
  rwa [e] at v

theorem stock {k : Nat} {i : Nibble} (g : Ready x (issue k y) i)
    (a : 662≤t) (r : t≤12000) :
    run x t (-1160)=Rotor.Front.Pair.Compass.stock (90+(t-662)) (-515-↑(t-662:Nat)) := by
  have v := (routed (n:=Apex.distance k) (r:=reader) (y:=supply (carry k y))
    g (by unfold Apex.distance;omega)).hears (t:=t-662) (j:=-515)
      (by change (-1736:Int)-9*↑(Apex.distance k)-2≤_;unfold Apex.distance;omega) (by decide)
  rw [start,Fir.view_run,view,←run_add,show 662+(t-662)=t by omega,
    if_neg (by omega)] at v
  exact v

end Rule30.TrackChime.Sprint
