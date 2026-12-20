import Rule30.BobbinRelayRailTwinStageLatchStockRun
import Rule30.BobbinRelayRailTwinStageRaceGuardBranch

/-!
Explicit initialization. A 44-ray seed starts both counts at zero.
Use k copies, then move the origin back by 22k−j pulses to obtain
(154k−j,j). The generated prefix is finite. Its right exterior is
blank and its western continuation is the finite timer supply.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

variable {x y : Tape} {n i j r k : Nat} {b : Bool}

def header : Nat := 0x1bedb084eee
def device := Rec.concat header.testBit 44 stock
def base (k : Nat) := 44+2932*k
def shift (k j : Nat) := 15*(22*k-j)
def amount (k j : Nat) := 154*k-j
def initial (k j : Nat) :=
  Rec.concat (passes device (shift k j+26)) (base k) (supply j false)

theorem init : Pair device 44 (Stage.marker false) active 0 0 := by
  have e : ∀ i<44,device i=header.testBit i := fun _ l => if_pos l
  have z : At device 44 active := by
    apply (Profile.launch e active.length).trans
    decide +kernel
  have t : Window device 0 44 header.testBit := by
    intro i hi
    rw [Nat.zero_add];exact e i hi
  have u : Live.fits 42 header (Stage.marker false)=true := by decide +kernel
  exact ⟨⟨rfl,shortTrace (j:=0) (b:=false) z,rfl,Live.fits_ok t u⟩,z⟩

theorem prepare (k : Nat) :
    Pair device (base k) (Stage.marker false) active (132*k) (22*k) := by
  have e : drop device 44=copies 2932 record k stock := by
    rw [device,Rec.tail,stock,fixed]
  have h := iterate (p:=132) (q:=22) (fun l h w =>
    ⟨FrontLow.active l h.forward w,passPositive h.backward w⟩) (by decide) init e
  simpa only [Nat.zero_add] using h.1

theorem rewind (h : Pair x n (Stage.marker false) active i (r+j)) :
    State (passes x (15*r)) n (i+r) j false := by
  have e := h.backward
  rw [cat] at e
  obtain ⟨a,d⟩ := At.take e
  have len : (train pulse [] r).length=15*r := by
    rw [train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
  rw [len] at d
  rw [At,len] at a
  have t : steps (passes x (15*r)) (15*(i+r))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  refine ⟨⟨rfl,shortTrace (j:=j) (b:=false) d,?_,by rw [t];exact h.forward.mark⟩,d,by simp⟩
  rw [t,aligned,Nat.mul_add,Profile.join,reverse_cancel,h.forward.train,aligned,a,append_train]

theorem transfer (hn : 2≤n) (h : State x n i j b) (e : ∀a<n,x a=y a) :
    State y n i j b := by
  have tr {v w : Tape} (a : ∀i<n, v i=w i) (t : Nat) : trace w n t=trace v n t :=
    (Profile.launch (x:=w) (y:=w) (n:=n) (fun _ _ => rfl) t).trans (Profile.launch a t).symm
  refine ⟨⟨rfl,(tr e _).trans h.front.incoming,
    (tr (through e _) _).trans h.front.train, Race.Guard.agree hn h.front.mark (through e _)⟩,
    (tr e _).trans h.back,h.valid⟩

theorem boot (hk : 0<k) (l : j≤22*k) :
    Ready (steps (initial k j) 26) (base k) (amount k j) j false := by
  have e := prepare k
  rw [show 22*k=22*k-j+j by omega] at e
  have h := rewind e
  rw [show 132*k+(22*k-j)=amount k j by unfold amount;omega] at h
  have u : ∀a<base k,passes device (shift k j+26) a=initial k j a :=
    fun _ ha => (if_pos ha).symm
  have y := through u 26
  rw [passes_add,cancel] at y
  have t := transfer (by unfold base;omega) h y
  exact ⟨t,by unfold base;omega,by unfold amount;omega,input t (Rec.tail _ _ _)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch.Stock
