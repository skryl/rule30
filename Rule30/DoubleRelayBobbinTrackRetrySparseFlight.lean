import Rule30.DoubleRelayBobbinTrackRetrySparseTiming

/-! For post-write trials, use each of the two actual moving
Queue signals as the origin of an intervention. A single-site
edit at emission flips the specified decision at the downstream
fixed column and does not change any earlier column output. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (g : Nat) (w : Word) (n : Nat)
local notation "Q" => Queue.panel p
local notation "X" => Encoding.row (Queue.code p) w

def emission (c : Channel) := elapsed p w n + (Q).P*due (3*n) c
def site (c : Channel) := (Q).tap (index (3*n) c)+↑(emission p w n c)
def flight (c : Channel) := tick p g (index (3*n) c)-emission p w n c
def intervene (c : Channel) :=
  changed g X (tick p g (index (3*n) c)) (flight p g w n c)

theorem generated (c : Channel) :
    run X (emission p w n c) (site p w n c)=
      name (reference Q (3*n)) (tape p w n).head? c := by
  change Ruler.frame X (elapsed p w n + (Q).P*due (3*n) c) ((Q).tap (index (3*n) c))=_
  rw [Ruler.add,arrival]
  exact immediate ..

theorem intervention (c : Channel) (h : emission p w n c<tick p g (index (3*n) c)) :
    let T := tick p g (index (3*n) c)
    0<flight p g w n c ∧
    (∀i,edited g X T (flight p g w n c) i≠run X (emission p w n c) i ↔ i=site p w n c) ∧
    (∀u,u<T → intervene p g w n c u=trace g X u) ∧
    intervene p g w n c T=(!trace g X T) := by
  intro T
  refine ⟨Nat.sub_pos_of_lt h,?_,before g X T (flight p g w n c),contact g X T _ (Nat.sub_le ..)⟩
  intro i
  have a := singleton g X T (flight p g w n c) i
  have b := index_at p g (index (3*n) c)
  rw [show T-flight p g w n c=emission p w n c by unfold T flight;omega,
    show (↑g:Int)-↑(flight p g w n c)=site p w n c by unfold site flight;omega] at a
  exact a

def far (width horizon : Nat) :=
  delay p width horizon+(Q).P*(2^(3*horizon)*3)

theorem in_time {width horizon : Nat} (c : Channel) (a : w.length≤width) (b : n≤horizon)
    (l : far p width horizon≤g) : emission p w n c<tick p g (index (3*n) c) := by
  have f : due (3*n) c≤2^(3*n)*3 := by cases c <;> simp only [due] <;> omega
  have z := Nat.le_trans f (Nat.mul_le_mul_right 3
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3*n≤3*horizon)))
  have e := Nat.add_lt_add_of_lt_of_le (postponed p a b) (Nat.mul_le_mul_left (Q).P z)
  exact Nat.lt_of_lt_of_le e (Nat.le_trans l (Nat.le_add_right ..))

theorem selected_high (h : w.length<n) (b : emission p w n .head<tick p g (3*n+1)) :
    let C := intervene p g w n .head
    let high := (tape p w n).head?=some true
    0<flight p g w n .head ∧ (run X (emission p w n .head) (site p w n .head)=false ↔ high) ∧
    reg p g C n=reg p g (trace g X) n ∧ (answer p g C n=some true ↔ ¬high) := by
  refine ⟨Nat.sub_pos_of_lt b,?_,flip_high g (flight p g w n .head) p n w h (Nat.sub_le ..)⟩
  rw [generated]
  cases (tape p w n).head? with
  | none => simp [name]
  | some v => cases v <;> simp [name]

theorem selected_low (h : w.length<n) (b : emission p w n .late<date p g n)
    (z : (tape p w n).head?≠some true) :
    let C := intervene p g w n .late
    let vacant := tape p w n=[]
    0<flight p g w n .late ∧ (run X (emission p w n .late) (site p w n .late)=true ↔ vacant) ∧
    reg p g C n=reg p g (trace g X) n ∧ (answer p g C n=none ↔ ¬vacant) := by
  have v := flip_low g (flight p g w n .late) p n w h (Nat.sub_le ..)
  refine ⟨Nat.sub_pos_of_lt b,?_,v.1,?_⟩
  · rw [generated,←List.head?_eq_none_iff]
    cases e : (tape p w n).head? with
    | none => simp [name]
    | some o =>
      cases o
      · simp [name]
      exact False.elim (z e)
  change answer p g (changed g X (date p g n) (flight p g w n .late)) n=none ↔ ¬tape p w n=[]
  rw [v.2,←List.head?_eq_none_iff]
  cases e : (tape p w n).head? with
  | none => simp [swap]
  | some o =>
    cases o
    · simp [swap]
    exact False.elim (z e)

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
