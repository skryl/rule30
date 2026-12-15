import Rule30.DoubleTapeQuadFlashCode

/-!
A single physical edit of any X write affects the alarm in its
own byte, then every subsequent byte. This proof includes times
between the toggle and the disturbed return.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Arithmetic Two.Feedback
open Five.Triple (Stage)
open Five.PairLatch (value)
set_option Elab.async false

variable {u : Job} {x : Row} {q : State} {v w : List Bool} {b : Bool}
  {i j k t a : Nat} {r : Stage}

theorem missed (one : u.y.amount=1) (pos : 0<i) (le : i≤u.n)
    (h : Ready u.script u.n i (run x a) q) (s : Gate.Avoid u i q)
    (t : Nat) (lt : a≤t+2972) : ¬(alarm 2).fires (run x t) := by
  have aux (m : Nat) (e : i+m=u.n) : ¬(alarm 2).fires (run x t) := by
    clear le
    induction m generalizing i a q with
    | zero =>
      rw [show i=u.n by omega] at h
      exact exclude (done h) lt
    | succ m ih =>
      obtain ⟨d,g⟩ := launch h (by omega) (constant u)
      rw [←run_add] at d g
      have z := s.step one pos
      by_cases near : t+2972<a+9170
      · exact fun p => z.1 ((d.window (by omega) (by omega)).mp p).2
      exact ih (by omega) g z (by omega) (by omega)
  exact aux (u.n-i) (by omega)

def moment (u : Job) (j k : Nat) (r : Stage) := (line u).instant j k r
def changed (u : Job) (j k : Nat) (r : Stage) := (line u).changed (word u 3) j k r
def challenge (u : Job) (j k : Nat) (r : Stage) := (line u).challenge (word u 3) j k r

theorem single (u : Job) (j k : Nat) (r : Stage) (a : Int) :
    let t := moment u j k r
    challenge u j k r t a≠run (word u 3) t a ↔ a=Alter.site (decide (j=0)) k r := by
  simp only [challenge,moment,Arithmetic.Channel.challenge,Nat.lt_irrefl,if_false,Nat.sub_self,run]
  exact Arithmetic.Channel.one _ _ _ _ _ _

theorem bounds (u : Job) (j : Nat) (r : Stage) (l : k<8) :
    9170*j≤moment u j k r ∧ moment u j k r≤9170*j+1235 := by
  change 9170*j≤9170*j+Alter.date (decide (j=0)) k r ∧
    9170*j+Alter.date (decide (j=0)) k r≤9170*j+1235
  have := Alter.bounds (decide (j=0)) k r l
  omega

theorem disturbed (two : u.x.amount=2) (lt : j<u.x.n) (e : (u.x.bytes j).bits=v++b::w)
    (r : Stage) :
    let y := run (changed u j v.length r) (1612-Alter.date (decide (j=0)) v.length r)
    Seen y 0 ∨ Seen y 3 := by
  have h := loaded u 3
  have a := h.walk u.first (by unfold Job.n;omega) (Nat.le_of_lt lt)
  obtain ⟨d,f⟩ := (line u).issue (show 0+j<u.n by unfold Job.n;omega) a.1 a.2
  have k : Arithmetic.Bank.mode .initial j=Alter.kind (decide (j=0)) := by
    simp [Arithmetic.Bank.mode,Alter.kind]
  rw [u.first j lt,Arithmetic.Bank.script,k] at d
  rw [Arithmetic.Channel.two_state two lt] at f
  have m : value (u.x.bytes j).bits=Five.Triple.Edit.expected (Alter.stage (decide (j=0))) := by
    rw [(Arithmetic.Channel.low_two two lt).2]
    by_cases z : j=0 <;> simp [z] <;> rfl
  exact edited (u:=u.x.bytes j) d f m e r

theorem altered (two : u.x.amount=2) (one : u.y.amount=1) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++b::w) (r : Stage) (t : Nat) :
    (alarm 2).fires (challenge u j v.length r t) ↔ ∃ i,i<j ∧ t=date i := by
  have l : v.length<8 := by
    have z := (u.x.bytes j).width
    rw [e,List.length_append,List.length_cons] at z
    omega
  have bnd := bounds u j r l
  rw [challenge,Arithmetic.Channel.challenge,←moment]
  split
  · rw [pulses two one]
    unfold date Job.n
    constructor <;> rintro ⟨i,m,z⟩ <;> exact ⟨i,by omega,z⟩
  rename_i late
  refine iff_of_false ?_ (by unfold date;rintro ⟨i,m,z⟩;omega)
  by_cases early : t+2972<9170*(j+1)
  · have eq : 1612-Alter.date (decide (j=0)) v.length r=date j-moment u j v.length r := by
      change _=9170*j+1612-(9170*j+Alter.date (decide (j=0)) v.length r)
      omega
    have p := disturbed two lt e r
    dsimp only at p
    rw [eq] at p
    intro a
    rcases p with p|p
    · have := ((p.window (by unfold date;omega) (by unfold date;omega)).mp a).2
      contradiction
    have := ((p.window (by unfold date;omega) (by unfold date;omega)).mp a).2
    contradiction
  obtain ⟨q,z,h,_⟩ := (loaded u 3).altered u.first (by unfold Job.n;omega) two lt e r
  have avoid : Gate.Avoid u (j+1) q := by
    refine ⟨?_,fun _ => z⟩
    rcases z with rfl|rfl <;> decide
  rw [Nat.zero_add,Arithmetic.Channel.challenge,←moment,
    show (line u).span=9170 by rfl,if_neg (by omega)] at h
  exact missed one (by omega) (by unfold Job.n;omega) h avoid _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
