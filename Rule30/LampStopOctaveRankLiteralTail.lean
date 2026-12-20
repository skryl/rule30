import Rule30.LampStopOctaveRankLiteral
import Rule30.TrackSpoolQuotientDelayTrailEnter

/-!
The literal gates also work with an arbitrary mixed suffix at
fixed positions. All suffix cells keep their original values
through the four operations. This protection alone does not advance
the suffix to another instruction.
-/
namespace Rule30.LampStop.Octave.Rank.Literal.Tail
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Trail (Format)
open TrackSpool.Quotient.Delay.Order (Word)
open Ruler (frame)
set_option maxHeartbeats 3000000

def layout : Format := ⟨⟨31,plate⟩,3840,28⟩
def data (a d v w : Bool) (s : Word) : Code :=
  (1024,false)::(1,!a)::(1536,!d)::(3072,!v)::(2048,!w)::layout.slots 0 s
def board (a d v w : Bool) (s : Word) :=
  layout.panel.board (data a d v w s) (layout.level s.length)
def date (a d v w : Bool) (s : Word) :=
  Spread.time (data a d v w s) (layout.level s.length)
def contact (a d v w : Bool) (s : Word) := frame (board a d v w s) (date a d v w s)

variable (a d v w : Bool) (s : Word)

theorem fixed :
    (data a d v w s).map Prod.fst=1024::1::1536::3072::2048::layout.weights 0 s.length ∧
    (data a d v w s).map Prod.snd=false::(a::d::v::w::s).map Bool.not := by
  obtain ⟨g,h,_⟩ := layout.active 0 s
  simp [data,g,h]

theorem charged :
    Pace.Halve.value (data a d v w s)=a.toNat+2*(index d v w+layout.pack 0 s) := by
  have t := (layout.active 0 s).2.2
  have h := fit (layout.slots 0 s)
  unfold Pace.Halve.value at t
  unfold data Pace.Halve.value index Routed.index Next.index Rank.slots
  cases a <;> cases d <;> cases v <;> cases w <;> simp [bound,sum] <;> omega

theorem small : index d v w≤layout.limit := by
  cases d <;> cases v <;> cases w <;> decide

theorem earliest :
    Spread.mark (contact a d v w s) 0 ∧
    ∀t<date a d v w s,¬Spread.mark (frame (board a d v w s) t) 0 :=
  layout.panel.first _ _

theorem finite :
    ∃r,(∀i,i< -32 → board a d v w s i=false) ∧ ∀i,r≤i → board a d v w s i=false :=
  ⟨_,layout.panel.finite _ _⟩

theorem gate :
    let y := contact a d v w s
    layout.Track y 0 (index d v w) s ∧ Routed.Run y a false false d v ∧ Stages y a d v w ∧
    ∀e, Routed.Run (put y 8 e) e false false d v ∧ Stages (put y 8 e) e d v w := by
  obtain ⟨u,z,h,r,j,t,p⟩ :=
    layout.enter _ 11 _ a s (small d v w) (by decide) (charged a d v w s)
  refine ⟨u,?_⟩
  unfold contact board date
  rw [t] at h r ⊢
  exact handoff z h r p

theorem safe : ∀t≤28,layout.Keeps (frame (contact a d v w s) t) 0 s :=
  fun t l => layout.visible (m:=index d v w)
    (by rw [Format.cap];exact Nat.lt_succ_of_le (small d v w)) t l (gate a d v w s).1

private theorem distant {x y : Row} (e : ∀i,i< -31 → x i=y i)
    (n : Nat) (j : Int) (l : j+2*↑n< -31) : frame x n j=frame y n j := by
  induction n generalizing j with
  | zero => rw [Ruler.origin,Ruler.origin];exact e _ (by omega)
  | succ n ih =>
    rw [HiddenTile.advance,HiddenTile.advance,ih j (by omega),
      ih (j+1) (by omega),ih (j+2) (by omega)]

theorem edited {t n : Nat} (l : t+n≤28)
    (y : Row) (e : ∀i,i< -31 → y i=frame (contact a d v w s) t i) :
    layout.Keeps (frame y n) 0 s := by
  intro k h
  have v := safe a d v w s _ l k h
  rw [Ruler.add] at v
  have m : 87≤layout.tap (0+k) := by
    have a := (layout.clearance 0 0 (by decide)).1
    have u : 87≤layout.tap 0 := by
      change layout.panel.edge 0+2*28+2<layout.tap 0 at a
      have b : layout.panel.edge 0≥31 := by decide
      omega
    by_cases z : k=0
    · subst k;exact u
    exact Nat.le_trans u (Nat.le_of_lt (layout.panel.dial.increasing
      (layout.ordered (i:=0) (j:=0+k) (by omega))))
  exact (distant e n _ (by unfold Format.ray;omega)).trans v

end Rule30.LampStop.Octave.Rank.Literal.Tail
