import Rule30.ForwardLoomReel

/-! A seven-cell word announces exactly the 442-tick returns.
Only two labels per block of seventeen are prescribed. -/
namespace Rule30.ForwardLoom.Reel
open HiddenTile

def key : Detector := ⟨1,[true,true,false,true,false,false,false],by decide⟩
def signature (i : Nat) := i=0 || i=1 || i=3
def Head (x : Row) := ∀ i : Fin 7,x (1+↑i.val)=signature i.val

theorem header (x : Row) : key.fires x ↔ Head x := by
  have a : ∀ i : Fin 7,key.pattern.get i=signature i.val := by decide
  unfold Head Detector.fires
  constructor
  · intro e i
    exact (e i).trans (a i)
  intro e i
  exact (e i).trans (a i).symm

def force (j : Nat) (b : Bool) :=
  if j%17=6 then true else if j%17=12 then false else b
def sample (u : Nat) (a b : Bool) (i : Nat) :=
  let k := 468-u
  let j := k/26
  window (force j a) (force (j+1) b) (1+u) (k%26+i)

def Matches (t : Nat) (a b : Bool) :=
  ∀i : Fin 7,sample t a b i.val=signature i.val
instance (t : Nat) (a b : Bool) : Decidable (Matches t a b) := by
  unfold Matches
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem unique : ∀t : Fin 442,∀a b,Matches t.val a b ↔ t.val=0 := by decide +kernel

variable {f : Labels} (h : Free f)

include h

theorem Free.force (j : Nat) (i : Int) (l : i%17=↑(j%17)) :
    force j (f i)=f i := by
  unfold Reel.force
  split
  · exact (h.1 i (by omega)).symm
  split
  · exact (h.2 i (by omega)).symm
  rfl

theorem bit (t : Nat) (i : Fin 7) :
    let j := ((26:Int)-↑t)/26
    run (row f) t (1+↑i.val)=sample (t%442) (f j) (f (j+1)) i.val := by
  let j := ((26:Int)-↑t)/26
  let k := 468-t%442
  have b := i.isLt
  have e : j%17=↑(k/26%17) := by unfold j k;omega
  have q : (j+1)%17=↑((k/26+1)%17) := by unfold j k;omega
  change _=sample (t%442) (f j) (f (j+1)) i.val
  rw [shifted,now,braid,lane,sample,h.force _ _ e,h.force _ _ q,window]
  have p (a : Bool) : clock a (1+t)=clock a (1+t%442) := by
    rw [clock,clock,show (1+t)%17=(1+t%442)%17 by omega]
  rw [p]
  split
  · rw [show (1+↑i.val+25-↑t)/26=j by unfold j;omega,
      show (((1:Int)+↑i.val+25-↑t)%26).toNat=(468-t%442)%26+i.val by omega]
  rw [show (1+↑i.val+25-↑t)/26=j+1 by unfold j;omega,
    show (((1:Int)+↑i.val+25-↑t)%26).toNat=(468-t%442)%26+i.val-26 by omega]

theorem timed (t : Nat) : key.fires (run (row f) t) ↔ t%period=0 := by
  rw [header,Head]
  simp only [bit h]
  exact unique ⟨t%442,by omega⟩ _ _

end Rule30.ForwardLoom.Reel
