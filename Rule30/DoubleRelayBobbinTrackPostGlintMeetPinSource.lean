import Rule30.DoubleRelayBobbinTrackPostGlintMeetPinData
import Rule30.DoubleRelayBobbinTrackNineteenFamily

/-! The two live letters in the nineteen-one Track family keep
their actual mutual spacing. The same physical source, with one
of those letters complemented, produces NOR and an all-time
stationary report. No other letter affects the installation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word)
open Nineteen (P)
open ForwardLoom.Echo (interrupted)
set_option Elab.async false

def width (w : Word) := w.length/9

/-- The encoder reads only the length and the two individual letters. -/
def row (w : Word) : Row :=
  let q := width w
  install (time q) (center q) ((w[2*q]?).getD false) ((w[6*q]?).getD false)

variable {w : Word} {r : Nat} {a b : Bool}

theorem size (h : Nineteen.Layout w r a b) : width w=2^r := by
  unfold width
  rw [h.size]
  omega

theorem placed (h : Nineteen.Layout w r a b) :
    row w=install (time (2^r)) (center (2^r)) a b := by
  have u := h.selected 1 (by decide)
  have v := h.selected 3 (by decide)
  rw [row,size h]
  rw [show 2*2^r=2^r*(2*1) by omega,show 6*2^r=2^r*(2*3) by omega,u,v]
  rfl

private theorem pos (r : Nat) : 1≤2^r := Nat.two_pow_pos _

theorem literal (h : Nineteen.Layout w r a b) (j : Int) :
    let q : Nat := 2^r
    row w j=if j=206*↑q-24 then a else if j=210*↑q-24 then !b else
      install (time q) (center q) false true j := by
  have z := pos r
  dsimp only
  rw [placed h,pins (family _ z)]
  have a₀ : (↑(center (2^r))-↑(time (2^r))+2:Int)=206*↑(2^r:Nat)-24 := by
    unfold center time;omega
  have b₀ : (↑(center (2^r))+↑(time (2^r))-2:Int)=210*↑(2^r:Nat)-24 := by
    unfold center time;omega
  rw [a₀,b₀]

theorem travelling (h : Nineteen.Layout w r a b) (t : Nat) (l : t<2*2^r) :
    run (row w) t (206*↑(2^r:Nat)-24+↑t)=a ∧
    run (row w) t (210*↑(2^r:Nat)-24-↑t)= !b := by
  have z := pos r
  have v := fly (family _ z) a b (t:=t) (by unfold time;omega)
  rw [placed h,show (206*↑(2^r:Nat)-24+↑t:Int)=↑(center (2^r))-↑(time (2^r))+2+↑t by
    unfold center time;omega,show (210*↑(2^r:Nat)-24-↑t:Int)=↑(center (2^r))+↑(time (2^r))-2-↑t by
    unfold center time;omega]
  exact v

theorem collision (h : Nineteen.Layout w r a b) :
    run (row w) (2*2^r) (center (2^r))=(a == b) ∧
    run (row w) (2*2^r+2) (center (2^r))= !(a || b) := by
  have f := family _ (pos r)
  have g := mid a b f.long f.even f.pos
  rw [placed h]
  exact ⟨by simpa [time] using g.1,g.2.2⟩

theorem source (h : Nineteen.Layout w r a b) :
    Column.detects (row w) ↔ Halts CTS.next CTS.halted (boundary P w) := by
  rw [placed h,detector (family _ (pos r)),Nineteen.decision h]

theorem restart (h : Nineteen.Layout w r a b) (s : Nat) :
    interrupted (row w) 1 s ↔ Halts CTS.next CTS.halted (boundary P w) := by
  rw [placed h,gate (family _ (pos r)),Nineteen.decision h]

theorem persistent (h : Nineteen.Layout w r a b) :
    Column.Heartbeat.intact (row w) ↔ ¬Halts CTS.next CTS.halted (boundary P w) := by
  rw [placed h,heartbeat (family _ (pos r)),Nineteen.decision h]
  cases a <;> cases b <;> decide

theorem alarm (h : Nineteen.Layout w r a b) :
    Pin.Passage.Verdict (fun v => run (row w) v 2) (!(a || b)) (418*2^r-49) ∧
    Pin.Passage.Verdict
      (Pin.Passage.movie (row w) (2*2^r+2) (center (2^r))) (a || b) (418*2^r-49) := by
  have z := pos r
  rw [placed h,show 418*2^r-49=time (2^r)+2*center (2^r)-3 by unfold time center;omega]
  exact ⟨verdict (family _ z) a b,reversed (family _ z) a b⟩

theorem complete (h : Nineteen.Layout w r false false) :
    Ends (boundary P w) (360*2^r) ∧ 360*2^r<418*2^r-49 ∧
    Column.initialPair (row w) (418*2^r-49-1) := by
  have z := pos r
  have e := Nineteen.ends h
  rw [h.size,show 40*(2^r*9)=360*2^r by omega] at e
  exact ⟨e,by omega,(alarm h).1.first rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Glint.Meet.Match
