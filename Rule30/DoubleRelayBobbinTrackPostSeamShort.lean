import Rule30.DoubleRelayBobbinTrackPostSeamThin

/-! Three western cells per hop, independent of the periods.
The fixed-site pulse cannot coexist with this short launch
condition on an eventually periodic candidate at late dates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 300000
open Resume (Record Board)
open TagRelay.Apex.Fixed (baseline)
open HiddenTile.Ivy.Fifo (Word)
set_option maxRecDepth 1750
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def Short (d : Record) (x : Row) := Open d x ∧ Body d x (3*d.hops)

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem openedBoard (a : Board P w) (i n : Nat) :
    let u := Resume.commit h a i n
    Open u.log u.board.x :=
  opened a.x (a.order i n).date (a.order i n).hops (Resume.permit a.clock P w i)

theorem opening (n : Nat) : Open (Resume.log h n) (Resume.row h) := by
  refine preservedOpen ?_ (Resume.fixed h n)
  cases n
  · exact openedBoard h _ _ _
  · exact openedBoard h _ _ _

theorem realized (n : Nat) : Short (Resume.log h n) (Resume.row h) :=
  ⟨opening h n,thin (limit h n) (by omega)⟩

include h in
theorem ratio (c : Clock) (d : Record) (r : c.d=38) (g : d.valid c P w) :
    139*d.date≤140*(d.hops+126) := by
  have m := (Resume.interval c h d.rank).1
  have f := Resume.gap_le c d.rank
  have p := g.2
  rw [g.1] at m
  rw [Resume.pin,g.1,Record.site,here,Clock.tap,r] at p
  unfold Resume.gap at f
  omega

theorem room (a q b p n : Nat) (r : 2*(300+a+b+p*q)≤n) :
    let d := Resume.log h n
    depth d a q b p≤3*d.hops := by
  have l := ratio h (Resume.clock h) _ rfl (Resume.all h n).1
  have s := (bounds h n).1
  unfold depth
  omega

variable {x : Row} {a q b p : Nat}

theorem excluded (e : Exterior (control 0) a q) (f : Exterior x b p)
    (u : 0<p) (v : 0<q) (n : Nat) (s : 2*(300+a+b+p*q)≤n)
    (w : Short (Resume.log h n) x) :
    run x (alarm (Resume.log h n)) (-884)=false := by
  have l := (bounds h n).1
  have r := room h a q b p n (by omega)
  exact noHigh e f u v w.1 (by omega) (fun j a b => w.2 j (by omega) b)

theorem eventuallySilent (f : Exterior x b p) (u : 0<p) :
    ∃N,∀n≥N,Short (Resume.log h n) x →
      run x (alarm (Resume.log h n)) (-884)=false := by
  obtain ⟨a,q,v,e⟩ := controlPeriod
  exact ⟨2*(300+a+b+p*q),fun n g => excluded h e f u v n g⟩

theorem shortTest (f : Exterior x b p) (u : 0<p) :
    ∃N,∀n≥N,let d := Resume.log h n
      Short d (Resume.row h) ∧ run (Resume.row h) (alarm d) (-884)=true ∧
      (Short d x → run x (alarm d) (-884)=false) := by
  obtain ⟨N,l⟩ := eventuallySilent h f u
  exact ⟨N,fun n g => ⟨realized h n,high h n,l n g⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
