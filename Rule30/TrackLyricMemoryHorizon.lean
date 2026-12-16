import Rule30.TrackLyricConfirm
import Rule30.TrackLyricHorizon

/-! A common-prefix test for either physical register program. All
Fixed instances agree with a short reference even if their auxiliary
bits vary arbitrarily. The first armed slots must be safe on this row. -/
namespace Rule30.TrackLyric.MemoryHorizon
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Latch (granted)
open Release (mount)
open scoped List
open Sender (East patch input leading zeroTape zeros)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1500

variable {control : Memory.Program} {p q : Nat}

def reference (e : Encoding) (n : Nat) :=
  e.row (patch (zeroTape n) [])

theorem sameInput (h : Controller.Repeats control p q)
    {u v : Word} (prefixEq : u <+: v) (a b : Word) (i : Nat)
    (hi : 524288*i+69413<12+2*u.length) :
    let e := Memory.install control false p q
    Memory.pickup (e.row (patch u a)) i=Memory.pickup (e.row (patch v b)) i := by
  dsimp only [Memory.pickup]
  apply light_cone
  intro j _ _
  by_cases f : j<8
  · rw [Memory.built h,Memory.built h,Controller.row,Controller.row,if_pos f,if_pos f]
  have x : East ((Memory.install control false p q).row (patch u a)) u a := Memory.east h false _
  have y : East ((Memory.install control false p q).row (patch v b)) v b := Memory.east h false _
  exact Sender.agreeEast prefixEq x y j (by omega) (by omega)

theorem mounted (e : Encoding) (a : Word → Word) (v : Word) :
    (mount e a).row v=e.row (patch v (a v)) := rfl

theorem agree (h : Controller.Repeats control p q)
    (m : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    {n i : Nat} (lo : n≤672987) (hi : 524288*i+69413<12+16*n) :
    let e := Memory.install control false p q
    Memory.pickup (reference e n) i=Memory.pickup ((mount e aux).row (Sender.input m s)) i := by
  dsimp only [reference]
  rw [mounted]
  exact sameInput h (leading m s lo) [] (aux (Sender.input m s)) i (by rw [zeros];omega)

theorem blocked (aux : Word → Word) (m : Two.CM.Table) (s : Two.CM.State)
    {n i : Nat} (lo : n≤672987) (hi : 524288*i+69413<12+16*n)
    (k : Nat) (delay : Nat → Nat)
    {x : Row} (h : East x (Sender.input m s) (aux (Sender.input m s))) :
    i<Sender.delivered program x (Sender.input m s).length (aux (Sender.input m s)).length delay k := by
  have q : TrackDuet.Ongoing program (Sender.input m s) :=
    (DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program m) (Two.CM.start m s)).ongoing
  have b := (leading m s lo).length_le
  rw [zeros] at b
  have v := Sender.lower program (Sender.input m s) k
  have t := Sender.limits (TrackChorus.A program (Sender.input m s) k)
  rw [Sender.delivered,Sender.offer,Sender.age h q]
  omega

variable (m : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
  {keep : Nat → Bool} {delay : Nat → Nat} {bad n i : Nat}

theorem noGrant (lo : n≤672987) (hi : 524288*i+69413<12+16*n)
    (w : Release.Once program ((Release.install aux).row (Sender.input m s))
      (Sender.input m s).length (aux (Sender.input m s)).length keep delay) :
    ¬granted (reference Latch.install n) i := by
  rintro ⟨e,z⟩
  have a := (agree Latch.periodic m s aux lo hi).symm.trans z
  obtain ⟨j,l,_,k,_,rfl⟩ := (Release.earlier w i).mp ⟨i,Nat.le_refl _,e,a⟩
  exact Nat.not_lt.mpr l (blocked aux m s lo hi k delay (Release.literal aux _))

theorem onlyError (lo : n≤672987) (hi : 524288*i+69413<12+16*n)
    (w : Confirm.OneError program ((Confirm.install aux).row (Sender.input m s))
      (Sender.input m s).length (aux (Sender.input m s)).length keep delay bad)
    (a : granted (reference (Memory.install Confirm.control false 0 14) n) i) : i=bad := by
  apply Classical.byContradiction
  intro e
  have z := (agree Confirm.repeats m s aux lo hi).symm.trans a.2
  obtain ⟨_,k,_,y⟩ := w.1 i ⟨a.1,z⟩ e
  exact Nat.ne_of_lt (blocked aux m s lo hi k delay (Confirm.literal aux _)) y

/-- The single external bit checked by track_lyric_negative.py. -/
def Observed := run (reference Latch.install 176000) 2690633 220=true

theorem stuck (h : Observed) (k : Nat) (l : 5≤k) :
    Penta.Toll.East.StrikeGrid.single ((Release.install aux).row (Sender.input m s)) (524288*k+70515) := by
  have e := agree Latch.periodic m s aux (n:=176000) (i:=5) (by decide) (by decide)
  have g : granted ((Release.install aux).row (Sender.input m s)) 5 := ⟨by decide,e.symm.trans h⟩
  exact (Release.signal aux (Sender.input m s) _).mpr ⟨k,rfl,5,l,g⟩

theorem veto (h : Observed) :
    ¬Release.Once program ((Release.install aux).row (Sender.input m s))
      (Sender.input m s).length (aux (Sender.input m s)).length keep delay :=
  fun w => noGrant m s aux (n:=176000) (i:=5) (by decide) (by decide) w ⟨by decide,h⟩

theorem falseAlarm (h : Observed) :
    ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,0⟩ ∧
      ∀t,Sender.after ((Release.install aux).row (Sender.input Two.CM.example3 ⟨0,0,0⟩)) t := by
  refine ⟨fun e => Nat.lt_irrefl _ ((Two.CM.example3_result 0 0).mp e),fun t => ?_⟩
  exact ⟨524288*(5+t)+70515,by omega,stuck _ _ aux h (5+t) (by omega)⟩

/-- Independent raw evidence for the confirmation receiver, which has
a different western stock. Its two enabled pickups both read high. -/
def Twin :=
  let x := reference (Memory.install Confirm.control false 0 14) 640000
  run x 2690633 220=true ∧ run x 10030665 220=true

theorem second (h : Twin) :
    Penta.Toll.East.StrikeGrid.single ((Confirm.install aux).row (Sender.input m s)) 10031987 := by
  have five := agree Confirm.repeats m s aux (n:=640000) (i:=5) (by decide) (by decide)
  have top := agree Confirm.repeats m s aux (n:=640000) (i:=19) (by decide) (by decide)
  exact (Confirm.reports aux (Sender.input m s) _).mpr
    ⟨19,rfl,⟨by decide,top.symm.trans h.2⟩,5,by decide,by decide,five.symm.trans h.1⟩

theorem exhausted (h : Twin) :
    ¬Confirm.OneError program ((Confirm.install aux).row (Sender.input m s))
      (Sender.input m s).length (aux (Sender.input m s)).length keep delay bad := by
  intro w
  have a := onlyError m s aux (n:=640000) (i:=5) (by decide) (by decide) w ⟨by decide,h.1⟩
  have b := onlyError m s aux (n:=640000) (i:=19) (by decide) (by decide) w ⟨by decide,h.2⟩
  omega

theorem secondAlarm (h : Twin) :
    ¬Two.CM.Terminates Two.CM.example3 ⟨0,0,0⟩ ∧
      Penta.Toll.East.StrikeGrid.single ((Confirm.install aux).row (Sender.input Two.CM.example3 ⟨0,0,0⟩)) 10031987 :=
  ⟨fun e => Nat.lt_irrefl _ ((Two.CM.example3_result 0 0).mp e),second _ _ aux h⟩

end Rule30.TrackLyric.MemoryHorizon
