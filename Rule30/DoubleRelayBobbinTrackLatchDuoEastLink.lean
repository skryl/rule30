import Rule30.DoubleRelayBobbinTrackLatchDuoEastWirePath

/-! A sender on the original command ray and two neighboring stationary
columns at the western destination. An intervention need not wait for
the western front. Flipping the original moving sample on an idle
command causes an early receipt on every copy. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (P v : Word)

def span (i d : Nat) := d+4*stepSize P v i-1
def seen (y : Row) (t : Nat) (a : Int) (u : Nat) :=
  ∃j, j≤u ∧ (run y (t+j) (a-1)=true ∨ run y (t+j) a=true)

def listen (y : Row) (t i d n : Nat) :=
  seen y (launch P v i d n-t) (post P v i d n) (span P v i d)

theorem delay_ok (i d : Nat) :
    d≤span P v i d ∧ span P v i d+1=d+4*stepSize P v i := by
  have := radius P v i
  unfold span;omega

theorem within (i d n : Nat) :
    post P v i d n≤site P v i (index P v i d n) ∧
    site P v i (index P v i d n)≤post P v i d n+↑(span P v i d) := by
  have u := location P v i d n
  have v' := radius P v i
  rw [post,anchor,lag,site,tap,span]
  unfold launch instant index
  omega

variable {y : Row} {a : Int} {t u : Nat}

theorem quiet :
    ¬seen y t a u ↔ zeros y t (a-↑u-1) (a+↑u) := by
  have q := silence y t (a+↑u) u
  rw [show a+↑u-↑(2*u+1:Nat)=a-↑u-1 by omega] at q
  simp only [hit,Int.add_sub_cancel] at q
  exact q

theorem from_ray (i d n : Nat)
    (b : run y t (site P v i (index P v i d n))=true) :
    seen y t (post P v i d n) (span P v i d) := by
  apply Classical.byContradiction
  intro g
  have m := within P v i d n
  have z := quiet.mp g
  exact Bool.false_ne_true ((z _ (by omega) m.2).symm.trans b)

variable {P v} {H : Prop} {i d n : Nat}

theorem low (h : Emitter P v H) (b : samples P v true i=false) (d n : Nat) :
    silent (row P v) (launch P v i d n)
      (post P v i d n-1) (post P v i d n) (span P v i d) := by
  apply (cone (by omega) _).mpr
  intro a l r
  have m := border P v i d n
  rw [eta,b,if_neg (by decide)] at m
  have q := delay_ok P v i d
  have e : a≤(launch P v i d n:Int)-3 := by
    rw [post,anchor,lag] at r;omega
  rw [launch,profile h (l:=by omega),b,active,Bool.toNat_false,Nat.mul_zero,
    (gate P v).fromSeed,Nat.mul_zero,Nat.zero_add,Ruler.frame]
  apply ((gate P v).e.start.after 1).2
  rw [show (gate P v).e.site=0 from rfl]
  unfold launch at e
  omega

theorem ordinary (h : Emitter P v H) (i d n : Nat) :
    listen P v (row P v) 0 i d n ↔ samples P v true i=true := by
  rw [listen,Nat.sub_zero]
  constructor
  · rintro ⟨j,l,g⟩
    cases b : samples P v true i
    case true => rfl
    have f := low h b d n j l
    rcases g with e|e
    · exact ((f _ (by omega) (by omega)).symm.trans e)
    exact ((f _ (by omega) (by omega)).symm.trans e)
  intro b
  exact from_ray P v i d n ((copy P v i _).trans b)

theorem sender (h : Emitter P v H) (b : samples P v true i=false) (d n : Nat) :
    listen P v (invert P v i) (tick P v i) i d n := by
  apply from_ray P v i d n
  have y := (changed h i (index P v i d n)).1
  rw [b] at y
  rw [launch,instant,date,Nat.add_sub_cancel_left]
  exact y

theorem linked (h : Emitter P v H) (b : samples P v true i=false) (d n : Nat) :
    ¬listen P v (row P v) 0 i d n ∧
    listen P v (invert P v i) (tick P v i) i d n :=
  ⟨fun y => Bool.false_ne_true (b.symm.trans ((ordinary h ..).mp y)),sender h b ..⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
