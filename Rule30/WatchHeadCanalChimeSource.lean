import Rule30.WatchHeadCanalChimeClock

/-! The four data cells contain the tape of the next real state.
Both high bits are still on the same rays at the next launch.
No intervention is needed to produce any of these states. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
open Flare.Focus.Path (state live)
open Compass.Pulse (Word)

def marked (a : Bool) := Halts CTS.next target.marked (CTS.initial program [a])
def shape := [4,0,0,0]
def tail : Word := [true,true,false]

theorem tag (a : Bool) : marked a ↔ a=true := by
  cases a
  · refine iff_of_false ?_ (by decide)
    rintro ⟨i,h⟩
    cases i
    · exact Bool.false_ne_true (Option.some.inj h.2)
    exact Queue.silent (p:=target) (c:=CTS.next (CTS.initial program [false])) rfl _ h
  exact iff_of_true ⟨0,⟨rfl,rfl⟩⟩ rfl

theorem writtenTape :
    (state program [true] 1).tape=flag ∧
    (state program [true] 2).tape=tail ∧
    (state program [true] 3).tape=[true,false] ∧
    (state program [true] 4).tape=[false] ∧
    CTS.halted (state program [true] 5) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem active : Flare.Focus.Path.live program [true] 2 := by
  intro i l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  all_goals exact fun h => List.cons_ne_nil _ _ h

variable (n : Nat)

theorem report (a : Bool) :
    Binary.Report (sender n a) shape 0 0 0 ↔ a=true := by
  have h := Binary.markedStep (sender n a) (p:=target) (loaded n a)
    (Binary.start _ (p:=program) (w:=[a]) rfl) 0
  apply h.symm.trans
  exact ⟨fun h => Option.some.inj h.2,fun e => ⟨rfl,congrArg some e⟩⟩

theorem launch : ∀d,Binary.Move (sender n true) shape ((sender n true).row 0) d ↔ d=85 :=
  Binary.rawMove _ (loaded n true) (k:=0) (b:=true) (w:=[]) rfl (Binary.room rfl _)

theorem tape : ∀j v,Binary.parse (sender n true) 4 ((sender n true).row 85) j v=true ↔
    1=j ∧ v=flag := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=sender n true) (w:=[true]) rfl
    (k:=1) (p:=program) (fun i h => active i (by omega))
  exact Binary.parsed _ e l

theorem pop : ∀d,Binary.Move (sender n true) shape ((sender n true).row 85) d ↔ d=6 := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=sender n true) (w:=[true]) rfl
    (k:=1) (p:=program) (fun i h => active i (by omega))
  exact Binary.rawMove _ (loaded n true) (k:=1) (b:=false) (w:=tail) e l

theorem raised : ∀j v,Binary.parse (sender n true) 4 ((sender n true).row 91) j v=true ↔
    2=j ∧ v=tail := by
  obtain ⟨_,e,l⟩ := Binary.reaches (c:=sender n true) (w:=[true]) rfl active
  exact Binary.parsed _ e l

theorem both :
    let q := sender n true
    q.row 91 (q.tap 3)=true ∧ q.row 91 (q.tap 4)=true := by
  dsimp only
  obtain ⟨_,b,c,_⟩ := addresses n
  rw [b,c]
  unfold Fast.Clock.row Ruler.frame
  simpa only [show (sender n true).x=board n true from rfl,
    show (sender n true).P*91=182 from rfl,show (↑(182:Nat):Int)=182 from rfl,
    show site n+30+182=site n+212 by omega,show site n+28+182=site n+210 by omega]
    using front n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime
