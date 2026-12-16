import Rule30.TrackBeaconSelected
import Rule30.TrackBeaconRelease

/-! One physical crossing per selected command bit, all on the
same trajectory. The alarm is tested at stationary sites. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin
open Residue.Deck (reverse)
open Rotor.Front.Pair.Compass.Queue.Tower
open Sentry.Canal.Rivet
set_option Elab.async false

def splice (c : Nat → Encoding) : Encoding where
  left := (c 0).left
  right := (c 0).right
  start w := (c (w.length/2)).start w
  data w := (c (w.length/2)).data w

theorem spliceRow (c : Nat → Encoding) (l : ∀k,(c 0).left=(c k).left)
    (r : ∀k,(c 0).right=(c k).right) (w : Word) :
    (splice c).row w=(c (w.length/2)).row w := by
  funext i
  rw [Encoding.row,Encoding.row]
  dsimp only [splice]
  rw [l (w.length/2),r (w.length/2)]

def compact := via (splice Line.code) records

theorem installed (u : Slots) : compact.row (tape u)=Line.board u.length (payload u) := by
  rw [compact,adapt,records,tape,project,
    spliceRow Line.code (fun _=>rfl) (fun _=>rfl),Line.encoded,(payloadShape u).1,
    Nat.mul_div_cancel_left _ (by decide)]

variable {u : Slots} {x y : Nat}

theorem intrinsic (g : Valid u x y) :
    Line.Seen (compact.row (tape u)) ↔ Stops (tape u) := by
  rw [installed,Line.threshold,←equivalent g,detects,prepared,HiddenTile.Balance.correct]

theorem ordinary (x y : Nat) :
    let w:=Script.input reverse ⟨0,x,y⟩
    Line.Seen (compact.row w) ↔ Stops w := by
  dsimp only
  rw [←normal]
  exact intrinsic (legal x y)

def contact (u : Slots) (a : Word) :=
  Ledger.site (Line.launch (payload u).length u.length) a

theorem copies {a b : Word} {d : Bool} (e : payload u=a++d::b) :
    let q:=index a.length
    let w:=tape u
    head w q=some d ∧ head w (w.length+(12*(q/8)+2+q%8))=some d ∧
    run (compact.row w) (Ledger.time a) (contact u a)=d := by
  obtain ⟨h,j⟩ := heads u a.length d (by
    rw [e,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl)
  refine ⟨h,j,?_⟩
  rw [installed,contact,e]
  exact Line.tap _ _ _ _

theorem intervention {a b : Word} (g : Valid u x x) (e : payload u=a++true::b) :
    let q:=contact u a
    let w:=tape u
    let s:=Ledger.time a
    let v:=run (compact.row w) s
    ¬Stops w ∧ ¬Line.Seen (compact.row w) ∧ v q=true ∧
      Line.fires (run (Sentry.flip v q) (Line.cutoff (payload u).length u.length-3-s)) := by
  have f : (a++true::b).count true=u.length := by
    rw [←e]
    have := (payloadShape u).2
    have := g.X
    have := g.Y
    omega
  refine ⟨fun h => Nat.lt_irrefl x ((criterion g).mp h),?_⟩
  dsimp only
  rw [installed,contact,e]
  exact Line.release a b _ f

end Rule30.TrackBeacon.Shuffle
