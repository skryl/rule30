import Rule30.DoubleRelayBobbinTrackSoloFenceReefLetterBank

/-! One independent physical read and write for each of arbitrarily many slots. A linear-size parallel version and a serial version with disjoint local execution cones. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Letter.Array
open Door
variable {n g i j k : Nat} {p : Data} {s : Int} {x : Row}

def pin (g n i k : Nat) := loc g n i-3*↑k
def date (k : Nat) := 4+6*k
def Fits (g k : Nat) := 0<k ∧ 9*k+18≤15*g

theorem senderLater (x : Row) (s : Int) (t u : Nat) (e : 2≤u) :
    sender x s (t+u)=sender (run x t) s u := by
  rw [sender,sender,show t+u-2=t+(u-2) by omega,
      show t+u-1=t+(u-1) by omega,run_add,run_add,run_add]

theorem receiveLater (x : Row) (s : Int) (t u : Nat) (e : 2≤u) :
    receive x s (t+u)=receive (run x t) s u := by
  rw [receive,receive,show t+u-2=t+(u-2) by omega,
      show t+u+1=t+(u+1) by omega,run_add,run_add,run_add]

theorem rawPin (a : At (run x 4) (loc g n i) (mark p i)) (u : 0<k) :
    sender x (pin g n i k) (date k)=send (mark p i) ∧
    receive x (pin g n i (k+1)) (date (k+1))=reply (mark p i) := by
  rw [date,date,senderLater _ _ _ _ (by omega),receiveLater _ _ _ _ (by omega)]
  exact ⟨(signal a (by unfold pin;omega) u).1,(signal a (by unfold pin;omega) (by omega)).2⟩

/-- Even letters strictly after a positive sender are actual cells.
The little execution cones are kept entirely away from earlier
inputs. No order of masks or number of active senders is assumed. -/
theorem localPins (p : Data) (e : i<n) (v : 2≤g) (w : Fits g k) :
    let y := board g n p
    run y 4 (loc g n i+2)=mark p i ∧
    sender y (pin g n i k) (date k)=send (mark p i) ∧
    receive y (pin g n i (k+1)) (date (k+1))=reply (mark p i) := by
  let y := board g n p
  let d := loc g n i
  let z : Row := fun j => if j<d+2 then stock j else y j
  have b : Base z (d+2) := by
    intro j l
    rw [show z j=stock j from if_pos l]
    exact cycle (by unfold d loc;omega)
  have c : result z (d+2)=mark p i := by
    rw [←gates p e v]
    simp [result,z,d,y,show ¬loc g n i+2+1<loc g n i+2 by omega,
      show ¬loc g n i+2+2<loc g n i+2 by omega]
  have a := launch b
  rw [c] at a
  have m := rawPin (i:=i) (p:=p) (g:=g) (n:=n) a w.1
  have same (t : Nat) (s : Int) (l : d-15*↑g+3<s-t) : run y t s=run z t s := by
    apply light_cone
    intro j lo _
    unfold z
    split
    · exact unaltered e v (by unfold d at *;omega) (by assumption)
    rfl
  have h := w.2
  have g₁ : run y 4 (d+2)=mark p i :=
    (same 4 _ (by omega)).trans (b.output.trans c)
  have g₂ : sender y (pin g n i k) (date k)=sender z (pin g n i k) (date k) := by
    unfold sender pin date
    rw [same _ _ (by unfold d;omega),same _ _ (by unfold d;omega),same _ _ (by unfold d;omega)]
  have g₃ : receive y (pin g n i (k+1)) (date (k+1))=
      receive z (pin g n i (k+1)) (date (k+1)) := by
    unfold receive pin date
    rw [same _ _ (by unfold d;omega),same _ _ (by unfold d;omega),same _ _ (by unfold d;omega)]
  exact ⟨g₁,g₂.trans m.1,g₃.trans m.2⟩

theorem parallel (p : Data) (e : i<n) :
    let y := board 2 n p
    sender y (pin 2 n i 1) 10=partAt (source n (mark p)) i ∧
    receive y (pin 2 n i 2) 16=reply (mark p i) := by
  rw [read _ e]
  exact (localPins p e (by decide : 2≤2) (by unfold Fits;decide : Fits 2 1)).2

theorem serial (p : Data) (e : i<n) :
    let y := board (2*n) n p
    sender y (pin (2*n) n i (2*i+1)) (12*i+10)=partAt (source n (mark p)) i ∧
    receive y (pin (2*n) n i (2*i+2)) (12*i+16)=reply (mark p i) := by
  have h := (localPins p e (by omega : 2≤2*n)
    (by unfold Fits;omega : Fits (2*n) (2*i+1))).2
  rw [show date (2*i+1)=12*i+10 by unfold date;omega,
      show date (2*i+1+1)=12*i+16 by unfold date;omega] at h
  rw [read _ e]
  exact h

end Letter.Array

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
