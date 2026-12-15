import Rule30.CompassQueueBinarySynchronyLive
import Rule30.WatchHeadCanalChimeResult

/-! Phase locking, the correct decoded tape, and the correct four raw
bits can coexist with a much earlier physical break on the same orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Synchrony
open Binary.Synchrony
open Watched.Control.Seven.Edge.Sound (Break)

abbrev original := sender 0 true
abbrev alignedSender := Binary.Synchrony.aligned (c:=original) 5 13
abbrev time := date original 5 13

theorem dates :
    alignedSender.P=130 ∧ time 0=1152 ∧ time 85=12202 ∧ time 91=12982 ∧
    ∀ n,time n%13=8 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro n
  exact Binary.Synchrony.phase original 5 13 (by decide) n

theorem sameLaunch :
    Binary.Loaded alignedSender program ∧
    Binary.Report alignedSender shape 0 0 0 ∧
    (∀d,Binary.Move alignedSender shape (alignedSender.row 0) d ↔ d=85) ∧
    (∀d,Binary.Move alignedSender shape (alignedSender.row 85) d ↔ d=6) := by
  refine ⟨Binary.Synchrony.loaded _ 5 (coef 13 6) (Chime.loaded 0 true),?_,?_,?_⟩
  · exact (markedSame 5 13 (p:=target) (w:=[true]) (Chime.loaded 0 true) rfl 0).mpr
      ((report 0 true).mpr rfl)
  · exact fun d => (moveSame 5 13 (Chime.loaded 0 true) 0 d).trans (launch 0 d)
  exact fun d => (moveSame 5 13 (Chime.loaded 0 true) 85 d).trans (pop 0 d)


theorem sameWrite :
    (∀j v,Binary.parse alignedSender 4 (alignedSender.row 85) j v=true ↔ 1=j ∧ v=flag) ∧
    (alignedSender.row 85 (alignedSender.tap 2),alignedSender.row 85 (alignedSender.tap 3),
     alignedSender.row 85 (alignedSender.tap 4),alignedSender.row 85 (alignedSender.tap 5))=key := by
  constructor
  · intro j v
    rw [show Binary.parse alignedSender 4 (alignedSender.row 85) j v =
        Binary.parse original 4 (original.row 85) j v from identical 5 13 _ _ _ _,tape]
  have e : original.E+85=Binary.age 1 flag := rfl
  have a (i : Nat) (l : i≤6) :
      alignedSender.row 85 (alignedSender.tap i)=original.row 85 (original.tap i) :=
    Binary.Synchrony.retained 5 (coef 13 6) e i l
  rw [a _ (by decide),a _ (by decide),a _ (by decide),a _ (by decide)]
  exact output 0

theorem tooEarly :
    Break original.x 1169 ∧ time 0<1169 ∧ 1169<time 85 ∧
    ∀ y : Row,(∀i : Int,i<1185 → y i=run original.x (time 0) i) →
      ∀ s≤17,∀i≤0,run y s i=run original.x (time 0+s) i := by
  refine ⟨sound,by decide,by decide,?_⟩
  intro y h s v i l
  rw [run_add]
  exact light_cone (fun j _ u => h j (by omega))

theorem newSites :
    original.tap 1+↑(time 0)=1185 ∧ original.tap 2+↑(time 85)=12233 ∧
    original.tap 3+↑(time 85)=12232 ∧ original.tap 4+↑(time 85)=12230 ∧
    original.tap 5+↑(time 85)=12227 := by
  rw [original,(input 0 true).1,(addresses 0).1,(addresses 0).2.1,(addresses 0).2.2.1,
    (addresses 0).2.2.2]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Synchrony
