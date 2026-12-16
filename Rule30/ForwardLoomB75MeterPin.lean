import Rule30.ForwardLoomB75MeterChart

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Rule30.Packet (Has)
open Rule30.Routing.Op (ready readied recover)
open Two.Feedback.Control

def setPin (x : Row) (pulse : Bool) : Row := fun j => if j= -3 then !pulse else x j

variable {x y : Row} {i : Phase}

def inline (x y : Row) (i : Phase) := Held x ((command (code false)).load y) i

theorem lowWord (g : inline x y i) :
    Has x (-19) 19 (code false) := (readied (shielded (codesGuard false)) g.base).1

theorem native (g : inline x y i) : x (-3)=true := by
  exact (lowWord g 16 (by decide)).symm

theorem quiet (g : inline x y i) : setPin x false=x := by
  funext j
  rw [setPin]
  split
  · rename_i e
    rw [e,native g]
    rfl
  rfl

theorem received (g : inline x y i) (pulse : Bool) :
    Has (setPin x pulse) (-19) 19 (code pulse) := by
  intro j hj
  have eq := bits pulse ⟨j,hj⟩
  dsimp only at eq
  rw [eq,setPin,lowWord g j hj]
  split <;> split <;> first | rfl | omega

theorem wordHeld (g : inline x y i) (pulse : Bool) :
    Has (setPin x pulse) 0 (width i) (data i) := by
  intro j hj
  rw [setPin,if_neg (by omega)]
  exact g.word _ hj

theorem lowPair (g : inline x y i) (pulse : Bool) (t k : Nat)
    (h : t<13) (r : k<2) :
    run (setPin x pulse) t (-19+t+k)=run x t (-19+t+k) := by
  have w : 8≤width i := (by decide : ∀i : Phase,8≤width i) _
  have a := (received g pulse).append (wordHeld g pulse)
  have b := (lowWord g).append g.word
  rw [←a.after (m:=2) t (by omega) k r,←b.after (m:=2) t (by omega) k r]
  exact tracePair i pulse ⟨t,h⟩ ⟨k,r⟩

theorem west (g : inline x y i) (pulse : Bool) (t : Nat) (h : t≤13) :
    ∀j : Int,j< -19+↑t → run (setPin x pulse) t j=run x t j := by
  induction t with
  | zero =>
    intro j hj
    rw [run,run,setPin,if_neg (by omega)]
  | succ t ih =>
    intro j hj
    have e (w : Int) (l : w< -17+↑t) : run (setPin x pulse) t w=run x t w := by
      by_cases u : w< -19+↑t
      · exact ih (by omega) w u
      rw [show w= -19+↑t+↑(w+19-↑t).toNat by omega]
      exact lowPair g pulse _ _ (by omega) (by omega)
    rw [run,run,Rule30.step,Rule30.step,e _ (by omega),e _ (by omega),e _ (by omega)]

theorem sameFuture (g : inline x y i) (pulse : Bool) :
    Held (setPin x pulse) ((command (code pulse)).load y) i := by
  have h := shielded (codesGuard pulse)
  obtain ⟨r,s⟩ := ready h y
  have a := (readied (shielded (codesGuard false)) g.base).2
  refine ⟨?_,wordHeld g pulse⟩
  intro j hj
  refine recover (n:=(-j).toNat) h (received g pulse) r ?_ _ (by omega) hj
  intro k _ hk
  rw [s _ hk,←a _ hk]
  exact west g pulse 13 (by decide) _ (by unfold command;dsimp;omega)

def feed (y : Row) := batch (commands false) y

theorem enters (g : Held x (feed y) i) (pulse : Bool) :
    Held (frame (setPin x pulse) 5) y (image pulse i) :=
  Holly.route (x:=setPin x pulse) (n:=width i) (a:=data i) (qs:=commands pulse)
    (ps:=paths pulse i) (w:=width (image pulse i)) (b:=data (image pulse i)) (y:=y)
    (commandsGuard pulse) (sameFuture (x:=x) (i:=i) (y:=batch (List.replicate 4 327684) y) g pulse)
    (pathsCheck pulse i)

end Rule30.ForwardLoom.B75.Meter
