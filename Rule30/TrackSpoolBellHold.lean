import Rule30.TrackSpoolBellRun
import Rule30.TrackSpoolFiveThirdRead

/-!
Leave the detector quiet for any prescribed number of complete
returns after the independent lanes. Moving the input train west
changes neither the programs nor the test at site zero. The third
dependent phase is a second, independent measurement of the result.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Second (span time)
set_option Elab.async false
set_option maxHeartbeats 2000000

def west (r n m : Nat) := position r (base r m+n+1) m
def waitFor (d n : Nat) := Clear.place (2*Depth.radius d+5) (west (Depth.radius d) n)
def third (x : Row) (d n m i : Nat) :=
  let r := Depth.radius d
  Five.Third.decode x (west r n m) r d (base r m) m i

variable {bs : Word} {d i n : Nat}

theorem seed (bs : Word) (d n : Nat) :
    (waitFor d n).row bs=start (Depth.radius d) (base (Depth.radius d) bs.length+n+1) bs :=
  Clear.placed _ _ _

theorem waiting (d n : Nat) (bs : Word) (t : Nat) (l : t≤whenAt (Depth.radius d) bs.length n) :
    ¬low ((waitFor d n).row bs) t := by
  rw [seed]
  exact early (by unfold base;omega) (Nat.lt_succ_self _) l

theorem noSignal (d n : Nat) (bs : Word) (t : Nat) (l : t≤date d bs.length (2*d+4+n)) :
    ¬low ((waitFor d n).row bs) t := by
  rw [date,Second.calendar,if_neg (by omega),show 2*d+4+n-(2*d+4)=n by omega] at l
  exact waiting d n bs t l

theorem decision (n : Nat) (h : Valid d bs) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings ((waitFor d n).row bs) := by
  rw [seed,source h,alarm h.1 (by have := Depth.tall d;omega) (by unfold base;omega)]

theorem measured (ne : bs≠[]) (l : bs.count false≤4) (k : 0<d) (n : Nat) (p : i≤2*d+9) :
    third (run ((waitFor d n).row bs) (date d bs.length i)) d n bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i) := by
  rw [seed]
  exact Five.Third.all (e:=base (Depth.radius d) bs.length)
    (west (Depth.radius d) n bs.length) ne l k (Nat.le_refl _) (by unfold base;omega) p

theorem joint (ne : bs≠[]) (l : bs.count false≤4) (k : 0<d) :
    let x := (waitFor d 5).row bs
    (∀ i≤2*d+9,third (run x (date d bs.length i)) d 5 bs.length i=
      iterateSource CTS.next (Depth.source d bs) (Code.elapsed (Depth.source d bs) i)) ∧
    (∀ t≤date d bs.length (2*d+9),¬low x t) ∧
    (Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings x) :=
  ⟨fun _ => measured ne l k 5,noSignal d 5 bs,decision 5 ⟨ne,Or.inr ⟨k,l⟩⟩⟩

theorem change (ne : bs≠[]) (d n : Nat) :
    let r := Depth.radius d
    let e := base r bs.length+n
    let y := toggle r e (e+1) bs
    let x := (waitFor d n).row bs
    (∀ t<due (e+1),y t 0=run x t 0) ∧ (check y (time (e+1)+18) ↔ ¬low x (time (e+1)+18)) := by
  dsimp only
  rw [seed]
  exact ⟨fun t l => insensitive _ _ _ _ _ t l,
    reversal ne (by have := Depth.tall d;omega) (by unfold base;omega) (Nat.le_succ _)⟩

end Rule30.TrackSpool.Bell
