import Rule30.DoubleRelayReelStationRewriteSlot

/-! Every source and destination pair, including the single-cell
substitutions, reaches the normal stem of the selected word. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open HiddenTile HiddenTile.Holly.Home
open Ivy.Bud (Stored)
open Rule30.Packet (Has evolve)
open Siren (controls tail spinSafe)
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 6000

structure Plan where
  size : Nat
  steps : String
  value : Nat
  path : Two.Feedback.Control.Dense.Steps

def chart : Form → Form → Bool → Plan
  | .one,.one,_ => ⟨25,"3333",5948952,
    [(23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")]⟩
  | .one,.three,_ => ⟨25,"3333",15586456,
    [(23,"31333"),(24,"31333"),(27,"13333"),(30,"13333"),(30,"33133"),(31,"13333"),(35,"33133"),(37,"13333")]⟩
  | .one,.two,true => ⟨25,"3333",7002584,
    [(29,"13333"),(30,"33331"),(30,"13333"),(32,"33133"),(32,"13333"),(32,"13333"),(33,"31333"),(32,"13333")]⟩
  | .one,.two,_ => ⟨25,"3333",11434456,
    [(25,"13333"),(24,"13333"),(25,"13333"),(25,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313")]⟩
  | .three,.one,true => ⟨21,"3333",89624,
    [(24,"13333"),(23,"13333"),(24,"33133"),(23,"13333"),(25,"13333"),(26,"13333"),(25,"13333"),(24,"33331")]⟩
  | .three,.one,_ => ⟨19,"3333",515608,
    [(21,"33331"),(21,"33133"),(22,"13333"),(23,"13333"),(25,"13333"),(26,"13333"),(25,"13333"),(24,"33331")]⟩
  | .three,.three,_ => ⟨21,"3333",769176,
    [(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313"),(20,"13333"),(22,"13333"),(23,"13333")]⟩
  | .three,.two,_ => ⟨21,"3333",1669592,
    [(21,"13333"),(21,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313")]⟩
  | .two,.one,true => ⟨15,"3333",24088,
    [(15,"31333"),(16,"31333"),(17,"13333"),(17,"13333"),(20,"33133"),(23,"13333"),(23,"13333"),(24,"33331")]⟩
  | .two,.one,_ => ⟨17,"3333",31256,
    [(18,"33313"),(20,"13333"),(20,"13333"),(22,"13333"),(23,"13333"),(21,"13333"),(23,"13333"),(24,"33331")]⟩
  | .two,.three,_ => ⟨14,"3333",5272,
    [(13,"33331"),(13,"33133"),(13,"13333"),(16,"13333"),(18,"33331"),(20,"31333"),(22,"13333"),(23,"13333")]⟩
  | .two,.two,_ => ⟨16,"113331",41432,
    [(18,"33133"),(20,"13333"),(21,"13333"),(23,"13333"),(24,"33331"),(25,"13333"),(23,"1331131"),(20,"33313")]⟩

variable {s : Form} {x y : Row} {h : Bool}

private theorem tested (s d : Form) (short : Bool) :
    let w := chart s d short
    Stride.elapsed (Stride.parse w.steps)=12 ∧
    Stride.checkSteps w.value w.size s.size (band s d short) (Stride.parse w.steps)=true ∧
    Ivy.Bud.check (Nine.length (phase d.pair)) (Nine.stem (phase d.pair))
      (controls 7) w.path w.size w.value=true := by
  cases s <;> cases d <;> cases short <;> decide +kernel

private theorem edge (s d : Form) (short : Bool) : ∀t : Fin 12,
    Packet.agree 2 (evolve (band s d short) t.val) (evolve s.strip t.val)=true := by
  cases s <;> cases d <;> cases short <;> decide +kernel

theorem west (d : Form) (short : Bool) (g : Prepared x y s.pair true h)
    (t : Nat) (l : t≤12) (j : Int) (u : j< -90+t) :
    run (edit s d short x) t j=run (run x 154) t j := by
  induction t generalizing j with
  | zero => exact outside _ _ _ (by omega)
  | succ t ih =>
    have r : 35≤s.size := by cases s <;> decide
    have b := ((changed d short g).after (m:=2) t (by omega)).replace
      (m:=2) (Nat.le_refl _) (edge s d short ⟨t,by omega⟩)
    have z := (raw g).after (m:=2) t (by omega)
    have w (i : Int) (k : i≤ -90+t+1) :
        run (edit s d short x) t i=run (run x 154) t i := by
      by_cases e : i< -90+t
      · exact ih (by omega) i e
      let a := (i-(-90+t)).toNat
      have f : a<2 := by unfold a;omega
      have q := (b a f).symm.trans (z a f)
      rwa [show (-90:Int)+t+a=i by unfold a;omega] at q
    rw [run,run,step,step,w _ (by omega),w _ (by omega),w _ (by omega)]

theorem routed (d : Form) (short : Bool) (g : Prepared x y s.pair true h) :
    Stored (Fir.view (run (edit s d short x) 12) (-78))
      (Holly.batch (controls 7) (tail (landing h y)))
      (chart s d short).size (chart s d short).value := by
  have q := (Routing.Op.readied (Holly.shielded spinSafe)
    (y:=Holly.batch (controls 7) (tail (landing h y))) (common g).base).2
  constructor
  · intro j l
    have e : run (Fir.view (run x 153) (-72)) 13 (j+13-19)=
        Holly.batch (controls 7) (tail (landing h y)) j := q _ l
    rw [Fir.view_run,←run_add,Fir.view,show -72+(j+13-19)= -78+j by omega,
      show 153+13=154+12 by rfl,run_add] at e
    rw [Fir.view,west d short g _ (by decide) _ (by omega)]
    exact e
  have a := Stride.sound (changed d short g) (tested s d short).2.1
  rw [(tested s d short).1] at a
  intro j l
  rw [a j l,Fir.view]
  congr 1
  omega

theorem sent (d : Form) (short : Bool) (g : Prepared x y s.pair true h) :
    Stored (Fir.view (run (edit s d short x) 116) (-126)) (tail (landing h y))
      (Nine.length (phase d.pair)) (Nine.stem (phase d.pair)) := by
  have q := Holly.route (y:=tail (landing h y)) (Siren.guards 7)
    (routed d short g) (tested s d short).2.2
  have e : Recurrent.frame (Fir.view (run (edit s d short x) 12) (-78)) (controls 7).length=
      Fir.view (run (edit s d short x) 116) (-126) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,Fir.view,Fir.view,show (controls 7).length=8 by rfl]
    congr 1
    omega
  rwa [e] at q

end Rule30.DoubleRelay.Reel.Station.Rewrite
