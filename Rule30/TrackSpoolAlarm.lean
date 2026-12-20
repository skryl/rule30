import Rule30.TrackSpoolCode

/-! A fixed detector for an unbounded family with one free site of
choice in an arbitrarily long tape. The first 000 is caused by the
initially changed bit, so this gives a marker for the restricted
language and does not detect arbitrary later queue exhaustion. -/
namespace Rule30.TrackSpool.Lanes
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false

theorem push (z : Int) (bs : Word) :
    place z (true::bs)=place (z+pitch) bs := by
  funext i
  rw [place]
  split
  · rename_i l
    rw [west _ _ _ (by unfold pitch;omega),cycle]
    exact congrFun (Window.live z) i
  rfl

theorem advance (z : Int) (n : Nat) (bs : Word) :
    place z (ones n++bs)=place (z+pitch*n) bs := by
  induction n generalizing z with
  | zero => simp [ones]
  | succ n ih =>
    rw [show ones (n+1)++bs=true::(ones n++bs) from rfl,push,ih,
      show z+pitch+pitch*↑n=z+pitch*↑(n+1:Nat) by unfold pitch;omega]

theorem liveRow (n : Nat) : code.row (ones n)=Pulse.base 252 := by
  rw [install,←List.append_nil (ones n),advance]
  funext i
  rw [place,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold pitch
  omega

theorem noAlarm (n : Nat) : ¬signal.eventually (code.row (ones n)) := by
  rw [liveRow]
  rintro ⟨t,h⟩
  exact Pulse.quiet _ _ _ ((detects _).mp h)

theorem released (z : Int) (bs : Word) :
    Loop.Prefix (Pulse.atSite (place z (false::bs)) z) := by
  intro i l
  rw [Pulse.atSite,place,if_pos (by omega)]
  exact Pulse.launch z i l

theorem whenFirst (a : Nat) (bs : Word) :
    Pulse.reports (code.row (ones a++false::bs)) (750+18000*a) := by
  rw [install,advance,show 750+18000*a=3*(250+6000*a) by omega,
    show 252+pitch*↑a=↑(250+6000*a:Nat)+2 by unfold pitch;omega]
  exact Pulse.first (released _ _)

theorem firstAlarm (a : Nat) (bs : Word) :
    signal.fires (run (code.row (ones a++false::bs)) (750+18000*a)) ∧
    ∀ k<750+18000*a,¬signal.fires (run (code.row (ones a++false::bs)) k) := by
  simp only [detects]
  exact whenFirst _ _

theorem one (a b : Nat) (v : Bool) :
    signal.eventually (code.row (marked a b v)) ↔ Halts CTS.next CTS.halted (source (marked a b v)) := by
  rw [single]
  cases v
  · exact ⟨fun _ => rfl,fun _ => ⟨_,(firstAlarm a (ones b)).1⟩⟩
  rw [whole]
  exact ⟨fun h => False.elim (noAlarm _ h),fun h => by contradiction⟩

theorem twinsSignal (a b : Nat) (v : Bool) :
    signal.eventually (code.row (twins (marked a b v))) ↔
      Halts CTS.next CTS.halted (source (twins (marked a b v))) := by
  rw [pairedHalt]
  cases v
  · rw [twinsDrop]
    exact ⟨fun _ => rfl,fun _ => ⟨_,(firstAlarm (a*2) (false::ones (b*2))).1⟩⟩
  rw [whole,double]
  exact ⟨fun h => False.elim (noAlarm _ h),fun h => by contradiction⟩

theorem togetherOnRow (a b : Nat) (v : Bool) :
    let w := marked a b v
    (∀ k y,2*k+y.toNat≤4 → display (code.row (twins w)) 252 w.length k y=
      iterateSource CTS.next (source (twins w)) (Code.elapsed (source (twins w)) (2*k+y.toNat))) ∧
    (signal.eventually (code.row (twins w)) ↔ Halts CTS.next CTS.halted (source (twins w))) ∧
    (v=false → Pulse.reports (code.row (twins w)) (750+36000*a)) := by
  dsimp only
  refine ⟨?_,twinsSignal _ _ _,?_⟩
  · intro k y l
    rw [install]
    exact four _ _ _ _ l
  rintro rfl
  rw [twinsDrop,show 750+36000*a=750+18000*(a*2) by omega]
  exact whenFirst (a*2) (false::ones (b*2))

end Rule30.TrackSpool.Lanes
