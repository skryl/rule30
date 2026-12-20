import Rule30.TrackSpoolBellPanel

/-!
Put the observation site at the origin. At every sufficiently late
return the same ray carries the odd/even phase. At the designated
arrival this ray supplies the second tick of a vertical 00. On an
undisturbed orbit this happens precisely on nonempty cold support.
-/
namespace Rule30.TrackSpool.Bell
open HiddenTile.Ivy.Fifo (Word)
open Second (span time load top)
set_option Elab.async false
set_option maxHeartbeats 2100000

def ray (z : Int) (r m : Nat) := edge (top z r) r m-11
def position (r v m : Nat) : Int := ↑(span r*m:Nat)-↑(Second.width r)-28-↑(time v)
def start (r v : Nat) (bs : Word) := load (position r v bs.length) r bs
def due (v : Nat) := time v+19

variable {r v e n : Nat} {bs : Word} {z : Int}

theorem placed (r v m : Nat) : ray (position r v m) r m+↑(due v)=0 := by
  unfold ray edge top position due;omega

theorem parity (z : Int) (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤e) :
    Cross.raw (load z r bs) (time e) (ray z r bs.length)=decide (bs.count false%2=1) := by
  have p := (send (finalPanel (n:=0) (Five.ordinary h z) ne a)).1
  rw [Nat.zero_add,Five.Count.parity] at p
  exact p

theorem arrive (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤v) :
    run (start r v bs) (time v+18) 0=false ∧
    run (start r v bs) (due v) 0=decide (bs.count false=0) := by
  let z := position r v bs.length
  have p := (send (finalPanel (n:=0) (Five.ordinary h z) ne a)).2
  have w : edge (top z r) r bs.length-11+↑(time v+19:Nat)=0 := placed r v bs.length
  rw [Nat.zero_add,Five.Count.fresh,Cross.raw,Cross.raw,w,
    show edge (top z r) r bs.length-10+↑(time v+18:Nat)=0 by omega] at p
  exact p

theorem atTime (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤v) :
    low (start r v bs) (time v+18) ↔ 0<bs.count false := by
  obtain ⟨p,q⟩ := arrive ne a h
  change _ ∧ run _ (due v) 0=false ↔ _
  simp only [p,q,decide_eq_false_iff_not,true_and];omega

theorem alarm (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤v) :
    rings (start r v bs) ↔ 0<bs.count false := by
  constructor
  · rintro ⟨t,p⟩
    apply Classical.byContradiction;intro k
    rw [start,load,Clear.uniform _ _ (by omega)] at p
    exact quiet _ _ p
  intro k
  exact ⟨_,(atTime ne a h).mpr k⟩

theorem apart (h : span r*bs.length≤e) (l : e<v) :
    position r v bs.length+↑(time e)+1<0 := by
  have g : 2^(e+1)≤2^v := Nat.pow_le_pow_right (by decide) l
  rw [Nat.pow_succ] at g
  have := Nat.lt_two_pow_self (n:=e)
  have := Second.future e
  have := Second.future v
  unfold position;omega

theorem early (h : span r*bs.length≤e) (l : e<v) (q : n≤time e) :
    ¬low (start r v bs) n := by
  have w := apart h l
  have p := Clear.east (position r v bs.length) (2*r+5) bs
  rw [low,start,load,Window.downstream p n _ (by omega),Window.downstream p (n+1) _ (by omega)]
  exact quiet _ _

theorem detects (d : Nat) (ne : bs≠[]) (a : 0<r) (h : span r*bs.length≤v)
    (k : bs.count false≤2) :
    Halts CTS.next CTS.halted (Depth.source d bs) ↔ rings (start r v bs) := by
  rw [alarm ne a h,Second.halts d ne (by simpa [Second.Count.fits,Second.Count.val] using k)]

end Rule30.TrackSpool.Bell
