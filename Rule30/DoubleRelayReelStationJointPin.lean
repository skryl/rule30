import Rule30.DoubleRelayReelStationJoint

/-! Erase the second one of the first child or the first one of the
second child. Either erasure changes the signal. Both together restore
it. No case modifies the remaining western program. -/
namespace Rule30.DoubleRelay.Reel.Station.Joint
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Rule30.Packet (Has evolve)
open Siren (controls tail spinSafe)
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- A high input means the corresponding one is intact. -/
def keep (a : Bool) (i : Int) (z : Row) := if a then z else Recurrent.toggle z i
def change (a b : Bool) (z : Row) := keep b (-69) (keep a (-72) z)
def edit (a b : Bool) (x : Row) := change a b (run x 154)
def band (a b : Bool) := strip ^^^ (if a then 0 else 1 <<< 18) ^^^ (if b then 0 else 1 <<< 21)
def output (a b : Bool) : Holly.Phase := if a=b then 0 else if a then 3 else 5
def nextData (a b : Bool) :=
  if a then (if b then 5948952 else 7002584) else (if b then 6092736 else 7319064)

variable {x y : Row} {c h : Bool}

theorem only (a b : Bool) (z : Row) (j : Int) :
    change a b z j≠z j ↔ (a=false ∧ j= -72) ∨ (b=false ∧ j= -69) := by
  by_cases e : j= -69
  · subst j;cases a <;> cases b <;> simp [change,keep,Recurrent.toggle]
  by_cases f : j= -72 <;> cases a <;> cases b <;> simp [change,keep,Recurrent.toggle,e,f]

theorem unchanged (x : Row) : edit true true x=run x 154 := rfl

theorem changed (a b : Bool) (g : Prepared x y (c,true) c h) :
    Has (edit a b x) (-90) 41 (band a b) := by
  have d := raw g
  cases a <;> cases b
  · exact Recurrent.changed (Recurrent.changed d 18) 21
  · exact (Recurrent.changed d 18).replace (by decide) (by decide +kernel)
  · exact (Recurrent.changed d 21).replace (by decide) (by decide +kernel)
  exact d.replace (by decide) (by decide +kernel)

theorem pins (a b : Bool) (g : Prepared x y (c,true) c h) :
    children (edit a b x)=[false,true,a,false,false,b,true,false] := by
  have e : children (edit a b x)=Refrain.digits 8 (band a b >>> 16) :=
    Refrain.part (m:=8) (changed a b g) 16 (by decide)
  rw [e]
  cases a <;> cases b <;> rfl

private theorem edge (a b : Bool) : ∀t : Fin 12,
    Packet.agree 2 (evolve (band a b) t.val) (evolve strip t.val)=true := by
  cases a <;> cases b <;> decide +kernel

/-- A cut moving one cell east per tick. Its first two cells agree
at every intermediate step, including where the ordinary light cone
would have allowed the edit to propagate into the program. -/
theorem west (a b : Bool) (g : Prepared x y (c,true) c h) (t : Nat) (l : t≤12)
    (j : Int) (u : j< -90+t) :
    run (edit a b x) t j=run (run x 154) t j := by
  induction t generalizing j with
  | zero =>
    exact Decidable.byContradiction (fun e => by
      have d := (only a b (run x 154) j).mp e
      omega)
  | succ t ih =>
    have d := ((changed a b g).after (m:=2) t (by omega)).replace
      (m:=2) (Nat.le_refl _) (edge a b ⟨t,by omega⟩)
    have z := (raw g).after (m:=2) t (by omega)
    have w (i : Int) (k : i≤ -90+t+1) :
        run (edit a b x) t i=run (run x 154) t i := by
      by_cases s : i< -90+t
      · exact ih (by omega) i s
      let r := (i-(-90+t)).toNat
      have f : r<2 := by unfold r; omega
      have q := (d r f).symm.trans (z r f)
      rwa [show (-90:Int)+t+r=i by unfold r;omega] at q
    rw [run,run,step,step,w _ (by omega),w _ (by omega),w _ (by omega)]

private theorem tested (a b : Bool) :
    Stride.checkSteps (nextData a b) 25 41 (band a b) (Stride.parse "3333")=true := by
  cases a <;> cases b <;> decide +kernel

theorem routed (a b : Bool) (g : Prepared x y (c,true) c h) :
    Stored (Fir.view (run (edit a b x) 12) (-78))
      (Holly.batch (controls 7) (tail (landing h y))) 25 (nextData a b) := by
  have q := (Routing.Op.readied (Holly.shielded spinSafe)
    (y:=Holly.batch (controls 7) (tail (landing h y))) (common g).base).2
  constructor
  · intro j l
    have e : run (Fir.view (run x 153) (-72)) 13 (j+13-19)=
        Holly.batch (controls 7) (tail (landing h y)) j := q _ l
    rw [Fir.view_run,←run_add,Fir.view,show -72+(j+13-19)= -78+j by omega,
      show 153+13=154+12 by rfl,run_add] at e
    rw [Fir.view,west a b g _ (by decide) _ (by omega)]
    exact e
  have d := Stride.sound (changed a b g) (tested a b)
  intro j l
  rw [d j l,Fir.view,show Stride.elapsed (Stride.parse "3333")=12 by rfl]
  congr 1
  omega

private def plans (a b : Bool) : Two.Feedback.Control.Dense.Steps :=
  match a,b with
  | true,true =>
    [(23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),(23,"13333"),
     (21,"13333"),(23,"13333"),(24,"33331")]
  | false,true =>
    [(26,"13333"),(27,"13333"),(29,"31333"),(30,"31333"),(32,"13333"),
     (35,"33331"),(35,"13333"),(35,"33133")]
  | true,false =>
    [(29,"13333"),(30,"33331"),(30,"13333"),(32,"33133"),(32,"13333"),
     (32,"13333"),(33,"31333"),(32,"13333")]
  | false,false =>
    [(28,"13333"),(27,"13333"),(29,"13333"),(28,"13333"),(29,"31333"),
     (28,"13333"),(27,"33133"),(28,"31333")]

private theorem flight (a b : Bool) :
    Ivy.Bud.check (Nine.length (output a b)) (Nine.stem (output a b))
      (controls 7) (plans a b) 25 (nextData a b)=true := by
  cases a <;> cases b <;> decide +kernel

theorem sent (a b : Bool) (g : Prepared x y (c,true) c h) :
    Stored (Fir.view (run (edit a b x) 116) (-126)) (tail (landing h y))
      (Nine.length (output a b)) (Nine.stem (output a b)) := by
  have q := Holly.route (y:=tail (landing h y)) (Siren.guards 7) (routed a b g) (flight a b)
  have e : Recurrent.frame (Fir.view (run (edit a b x) 12) (-78)) (controls 7).length=
      Fir.view (run (edit a b x) 116) (-126) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view,show (controls 7).length=8 by rfl]
    congr 1
    omega
  rwa [e] at q

end Rule30.DoubleRelay.Reel.Station.Joint
