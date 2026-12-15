import Rule30.DoubleTapeProbeLogicWrite
import Rule30.TwoFiveJoint

/-! Enter the panel at the tick-21 phase. All inputs share the
same lower program. One cell carries the data. Three cells encode
the enable. At the next tick ray −17 contains enable AND NOT data,
and this very output is retained at the next full opening. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel.Contact
open Ruler Receiver.Wave.Dispatch Two.Feedback
open Five.Joint (accept accepted)
set_option Elab.async false

def base (n : Nat) := make false false true (n+8) (fun _ => false)
def switch (u : Bool) (n : Nat) := replace (base n) u false true
def arm := Five.FromRay.load (fun _ => true) (-17) 1 accept
def enable (j : Int) := j= -15 ∨ j= -13 ∨ j= -12
instance (j : Int) : Decidable (enable j) := by unfold enable;infer_instance
def source (u b : Bool) (n : Nat) : Row := fun j =>
  if j< -17 then arm j else if j= -17 then true else if j= -16 then b
  else if enable j then !u else if j= -14 then false else frame (base n) 21 j
def result (u b : Bool) := u && !b
def offset := Five.FromRay.distance (-17) 1 accept
def board (u b : Bool) (n : Nat) := Five.FromRay.board (source u b n) (-17) 1 accept
def date := Five.Receiver.date 1 accept
def front (u b : Bool) (n t : Nat) : Row := fun j => run (board u b n) t (j+t+offset)

variable {u b : Bool} {n t : Nat}

theorem switch.ready (u : Bool) (n : Nat) : Ready (switch u n) u false true (n+8) :=
  (make.ready false false true _ _).set ..

private theorem layout (u : Bool) (n : Nat) :
    Fits (frame (switch u n) 21) (-17) 6 (1+54*(!u).toNat) := by
  have h := switch.ready u n
  have ok : ∀ a : Bool, let z := bits a false true
    z<2^15 ∧ 15≤Quick.clear (z ||| (3415 <<< 15)) 27 9 ∧
    17≤Quick.clear (nine z 15) 19 2 := by decide +kernel
  have q : ∀ a : Bool, let z := Wheel.panel (bits a false true) 15 false
    6≤Quick.clear z 18 10 ∧ LowEq (evolve z 10) (1+54*(!a).toNat) 6 :=
    by decide +kernel
  obtain ⟨a,c,d⟩ := ok u
  have r := Wheel.probe (w:=15) h.2 h.1.probe.1 a c d
  rw [h.1.probe.2,decide_eq_false (by omega),Bool.false_xor] at r
  rw [show 21=11+10 by decide,Ruler.add]
  intro i hi
  exact (Quick.reveal r 10 i (Nat.lt_of_lt_of_le hi (q u).1)).trans ((q u).2.read i hi)

theorem source.input (u b : Bool) (n : Nat) :
    source u b n (-17)=true ∧ source u b n (-16)=b ∧ source u b n (-15)= !u := by
  simp [source,enable]

theorem source.output (u b : Bool) (n : Nat) :
    frame (source u b n) 1 (-17)=result u b := by
  obtain ⟨r,s,t⟩ := source.input u b n
  rw [Rotor.tick,show (-17:Int)+1= -16 by decide,show (-17:Int)+2= -15 by decide,r,s,t]
  cases u <;> cases b <;> decide

theorem source.shared (u b : Bool) (n : Nat) (j : Int) (lo : -15≤j) :
    source u b n j=frame (switch u n) 21 j := by
  by_cases e : -11≤j
  · have g (i : Int) (l : -11≤i) : switch u n i=base n i := by
      rw [switch,replace,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [Ruler.same g _ _ e,source,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by unfold enable;omega),if_neg (by omega)]
  have t := layout u n (j+17).toNat (by omega)
  rw [show (-17:Int)+↑(j+17).toNat=j by omega] at t
  rw [t,source,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rcases show j= -15 ∨ j= -14 ∨ j= -13 ∨ j= -12 by omega with rfl|rfl|rfl|rfl <;>
    cases u <;> simp [enable] <;> decide

theorem source.held (u b : Bool) (n : Nat) :
    Ready (frame (source u b n) 517099) (!u) b (result u b) n := by
  have q := (switch.ready u n).retain (source.shared u b n)
  rwa [(source.input ..).2.1,source.output] at q

theorem source.good (u b : Bool) (n : Nat) :
    Five.FromRay.Good (source u b n) (-17) 1 accept := by
  have h : Five.FromRay.Good arm (-17) 1 accept := Five.FromRay.default_good (fun _ => true) (-17) 1 accept
  have e (i : Int) (l : i≤ -17) : source u b n i=arm i := by
    by_cases a : i= -17
    · subst i
      exact (source.input ..).1.trans (Five.FromRay.high (fun _ => true) (-17) 1 (Five.Receiver.arm 1 accept) (-17) (Int.le_refl _)).symm
    exact if_pos (by omega)
  apply h.other
  intro i hi
  rw [Rotor.tick,Rotor.tick,e _ (by omega),e (i+1) (by omega)]
  by_cases a : i= -18
  · subst i
    rw [show (-18:Int)+1= -17 by decide,←e (-17) (by decide),(source.input ..).1,
      Bool.true_or,Bool.true_or]
  rw [e _ (by omega)]

theorem physical (u b : Bool) (n t : Nat) : front u b n t=frame (source u b n) t :=
  funext (Five.FromRay.physical _ _ _ _ t)

theorem board.alarm (u b : Bool) (n t : Nat) :
    Five.detector.fires (run (board u b n) t) ↔ t=date ∧ result u b=true := by
  rw [board,(source.good u b n).pulse,accepted,source.output]
  rfl

theorem board.shared (u b : Bool) (n : Nat) :
    let out := front u b n 1 (-17)
    out=result u b ∧ Ready (front u b n 517099) (!u) b out n ∧
    (∀ t, Five.detector.fires (run (board u b n) t) ↔ t=date ∧ out=true) := by
  dsimp only
  rw [physical,source.output,physical]
  exact ⟨rfl,source.held ..,board.alarm u b n⟩

theorem board.single (u : Bool) (n : Nat) (j : Int) :
    board u false n j≠board u true n j ↔ j= -16+offset := by
  rw [board,board,Five.FromRay.position,Five.FromRay.position,
    ←show offset=Five.FromRay.distance (-17) 1 accept by rfl]
  by_cases e : j-offset= -16
  · rw [e,(source.input ..).2.1,(source.input ..).2.1]
    simp [show j= -16+offset by omega]
  simp [source,e,show j≠ -16+offset by omega]

theorem board.enable (b : Bool) (n : Nat) (j : Int) :
    board false b n j≠board true b n j ↔ enable (j-offset) := by
  rw [board,board,Five.FromRay.position,Five.FromRay.position,
    ←show offset=Five.FromRay.distance (-17) 1 accept by rfl]
  by_cases g : Contact.enable (j-offset)
  · simp [source,g,show ¬j-offset< -17 by unfold Contact.enable at g;omega,
      show j-offset≠ -17 by unfold Contact.enable at g;omega,
      show j-offset≠ -16 by unfold Contact.enable at g;omega]
  simp [source,g]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Panel.Contact
