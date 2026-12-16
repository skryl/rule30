import Rule30.DoubleRelayBobbinTrackHeddlePaceData
import Rule30.Plan.Horizon

/-! A fixed two-rule program. Each complementary pair issues exactly one packet, with length determined by its first bit. The intervening heads are part of the specification. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 2500000

def pair (b : Bool) := [b,!b]
def packet (b : Bool) := if b then [true,false] else [false,true,false]
def program : Program := ⟨2,by decide,fun i => packet (decide (i.val=0))⟩

variable (v : Data)

def seed := pair (v 0) ++ pair (v 1) ++ pair (v 2)
def stream := packet (v 0) ++ packet (v 1) ++ packet (v 2)
def state (k : Nat) := iterateSource CTS.next (CTS.initial program (seed v)) k
def head (k : Nat) := (state v k).tape.head?
def write (k : Nat) := if head v k=some true then program.rules (state v k).phase else []
def writer (j : Fin 3) := 2*j.val+(if v j then 0 else 1)
def child (j : Fin 3) := 6+turn v j.val

theorem firstPass :
    (state v 6).tape=stream v ∧ (state v 6).phase.val=0 ∧ (stream v).length=turn v 3 := by
  unfold state seed stream turn
  change _ ∧ _ ∧ _ = 0 + gap (v 0) + gap (v 1) + gap (v 2)
  cases v 0 <;> cases v 1 <;> cases v 2 <;> decide

def digits (a b c : Bool) : Data := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

theorem unpack : digits (v 0) (v 1) (v 2)=v := by
  funext i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

theorem pairs (j : Fin 3) :
    head v (2*j.val)=some (v j) ∧ head v (2*j.val+1)=some (!v j) ∧
    write v (2*j.val) ++ write v (2*j.val+1)=packet (v j) ∧
    head v (writer v j)=some true ∧ write v (writer v j)=packet (v j) ∧
    CTS.frontier (CTS.initial program (seed v)) (writer v j)=child v j := by
  have g : ∀a b c : Bool,∀i : Fin 3,let w := digits a b c
      head w (2*i.val)=some (w i) ∧ head w (2*i.val+1)=some (!w i) ∧
      write w (2*i.val) ++ write w (2*i.val+1)=packet (w i) ∧
      head w (writer w i)=some true ∧ write w (writer w i)=packet (w i) ∧
      CTS.frontier (CTS.initial program (seed w)) (writer w i)=child w i := by decide +kernel
  simpa only [unpack] using g (v 0) (v 1) (v 2) j

theorem heads (j : Fin 3) (i : Nat) (l : i<gap (v j)) :
    head v (child v j+i)=(packet (v j))[i]? ∧
    (packet (v j))[i]?=some (decide (i+2=gap (v j))) := by
  have k : i<3 := by unfold gap at l;split at l <;> omega
  have g : ∀a b c : Bool,∀r : Fin 3,∀s : Fin 3,let w := digits a b c
      s.val<gap (w r) → head w (child w r+s.val)=(packet (w r))[s.val]? ∧
      (packet (w r))[s.val]?=some (decide (s.val+2=gap (w r))) := by decide +kernel
  have h := g (v 0) (v 1) (v 2) j ⟨i,k⟩
  rw [unpack] at h
  exact h l

theorem cover {k : Nat} (l : k<turn v 3) :
    ∃j : Fin 3,∃i<gap (v j),k=turn v j.val+i := by
  have e0 : turn v 1=gap (v 0) := by simpa [show turn v 0=0 by rfl] using next v 0
  have e1 : turn v 2=turn v 1+gap (v 1) := next v 1
  have e2 : turn v 3=turn v 2+gap (v 2) := next v 2
  by_cases h : k<turn v 1
  · exact ⟨0,k,by omega,by change k=0+k;omega⟩
  by_cases a : k<turn v 2
  · exact ⟨1,k-turn v 1,by omega,by change k=turn v 1+(k-turn v 1);omega⟩
  exact ⟨2,k-turn v 2,by omega,by change k=turn v 2+(k-turn v 2);omega⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
