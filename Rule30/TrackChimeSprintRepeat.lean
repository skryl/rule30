import Rule30.TrackChimeSprintOverlap

namespace Rule30.TrackChime.Sprint
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 2500000

/-! The fast ordinary hop can repeat on a single fixed control.
The same ultimately periodic west works for any number of hops,
both bits and arbitrary high continuations. -/

open Rule30.HiddenTile.Holly.Home.Sixteen (place placed repeating limit)

def control (h : Hop) : Row := fun i =>
  if i<0 then prepare h ((-i).toNat/(ticks h+width h)+1) (fun _ => false) i else false

variable {h : Hop} {x : Row} {b : Bool}

theorem positive (h : Hop) : 0<ticks h := by unfold ticks;omega

theorem slower (h : Hop) : 16*width h<7*ticks h := by
  unfold width ticks
  omega

theorem installed (h : Hop) : LeftEq (control h) (load h (control h)) := by
  have bound (i : Nat) : i≤(ticks h+width h)*(i/(ticks h+width h)+1) := by
    rw [Nat.mul_succ]
    have := positive h
    have a := Nat.div_add_mod i (ticks h+width h)
    have b := Nat.mod_lt i (show 0<ticks h+width h by omega)
    omega
  intro j l
  rw [control,if_pos l,prepare]
  apply same _ l
  intro i a b
  rw [control,if_pos b]
  apply stable _ _ _ _ b
  · have q := bound (-j).toNat
    rw [Nat.mul_succ] at q
    omega
  have := bound (-i).toNat
  omega

theorem automatic (g : Courier.Port x (control h) b) (n : Nat) :
    Courier.Port (trip h x n) (control h) b := by
  induction n with
  | zero =>
    rw [show trip h x 0=x by funext i;rw [trip,view];simp [run]]
    exact g
  | succ n ih =>
    have e : trip h x (n+1)=move h (trip h x n) := by
      funext i
      rw [trip,Nat.mul_succ,Nat.mul_succ,move,trip,Fir.view_run,←run_add,view,view,view]
      congr 1;omega
    rw [e]
    exact send h ⟨ih.1.trans (installed h),ih.2⟩

theorem recurring (h : Hop) (b : Bool) (east : Row) (n : Nat) :
    run (Courier.initial (control h) b east) (ticks h*n) (4-↑(width h*n:Nat))=b := by
  have a := (Courier.window (automatic (h:=h) (Courier.startup _ b east) n)).2.2.2.2
  rw [trip,view,show -↑(width h*n:Nat)+(4:Int)=4-↑(width h*n:Nat) by omega] at a
  exact a

theorem exterior (h : Hop) :
    ∃a p,0<p ∧ a+p≤limit (ticks h) (ticks h+width h) ∧
      Birch.Exterior (control h) a p := by
  have g := Courier.collect (b:=false) (placed (control h) (Courier.label false))
  have := slower h
  apply repeating (i:=Courier.label false) (by omega) (by omega)
  rw [show (↑(ticks h):Int)-↑(ticks h+width h:Nat)= -↑(width h) by omega]
  have r := (automatic g 1).1
  rw [trip,Nat.mul_one,Nat.mul_one] at r
  exact r

theorem fast (b : Bool) (east : Row) (n : Nat) :
    run (Courier.initial (control far) b east) (146800640*n) (4-↑(64033661*n:Nat))=b := by
  have a := recurring far b east n
  rw [geometry.1,geometry.2.1] at a
  exact a

/-- A fixed finite setting arbitrarily close to 7/16. -/
def family (m : Nat) : Hop where
  lane := 148
  spins := 16*m+10
  turns := [12]
  room := by decide
  left := by omega
  reset := by
    intro b
    have e (i : Nibble) : turn (16*m+10) i=turn 10 i := by
      apply Fin.ext
      change ((arrive i).val+(16*m+10))%16=((arrive i).val+10)%16
      omega
    rw [e]
    cases b <;> decide +kernel

theorem limitSpeed (m : Nat) :
    width (family m)=1373+112*m ∧ ticks (family m)=23628+256*m ∧
    7*ticks (family m)=16*width (family m)+143428 := by
  rw [width,ticks]
  change 1451+7*(16*m+10)-148=1373+112*m ∧
    4264+10*148+16*(16*m+10)+17724=23628+256*m ∧
    7*(4264+10*148+16*(16*m+10)+17724)=16*(1451+7*(16*m+10)-148)+143428
  omega

end Rule30.TrackChime.Sprint
