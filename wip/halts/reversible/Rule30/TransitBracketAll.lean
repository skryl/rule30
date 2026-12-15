import Rule30.TransitBracketFast

/-!
At the sharp Ring threshold the startup obstruction lasts as long
as needed. The packed Bell threshold is attained by a program that
consumes a newly generated one. Arbitrary phase, startup delay,
movie length and site offset are allowed.
-/
namespace Rule30.Transit.Bracket.Short
open Rotor.Front.Pair.Compass
open _root_.Rule30.Plan (pilot)
open Pulse (Word)
open Stride (Repeat)

theorem binary : ((Binary.setup pilot.prog).marked pilot).late (2*Pilot.rate) (14*Pilot.rate) := by
  intro i
  have blank : ∀ j>Queue.stop pilot.prog, (Queue.panel pilot.prog).e.seed j=false :=
    HeadSplit.above _ _
  have r : Repeat (Queue.panel pilot.prog).e.seed 2 (Queue.stop pilot.prog+1) := by
    intro j l
    rw [(Pulse.dark blank 2).2 _ (by omega),blank _ (by omega)]
  obtain ⟨n,a,b⟩ := aligned (f:=(Binary.setup pilot.prog).marked pilot) (b:=false) r (queueMatch pilot) i
  obtain ⟨u,v,w⟩ := pilotWords n a
  refine ⟨word false false n,word true false n,word false true n,word true false (n+2),
    zero pilot n,u,v,w,?_,?_,b⟩ <;>
    simp only [Plan.marked,Binary.setup,Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,
      word,Queue.body,show false.toNat=0 from rfl,show true.toNat=1 from rfl,
      Pilot.rate,Pilot.program,Nat.mul_add] <;> omega

theorem hex : Hex.board.late 64 768 := by
  intro i
  have h : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  obtain ⟨n,a,b⟩ := aligned (f:=Hex.board) (b:=false) h hexMatch i
  obtain ⟨u,v,w⟩ := pilotWords n a
  have d (x : Option Bool) : Ring.digit true x=Ring.digit false x+2 := by
    cases x with
    | none => rfl
    | some b => cases b <;> rfl
  refine ⟨word false false n,word true false n,word false true n,word true false (n+2),
    zero pilot n,u,v,w,?_,?_,b⟩ <;>
    simp only [Hex.board,word,Ring.body,List.head?_cons,d,
      show Ring.digit false (some false)=12 from rfl,
      show Ring.digit false (some true)=6 from rfl] <;> omega

theorem bell (z : Nat) : (Chime.setup table z).late 45056 704 := by
  intro i
  have h : Repeat HeadPilot.seed 26 0 := HeadPilot.reset
  obtain ⟨n,a,b⟩ := aligned (f:=Chime.setup table z) (b:=true) h (bellMatch table z) i
  obtain ⟨u,v,w⟩ := tableWords n a
  have age (a b : Bool) : (Chime.setup table z).age (word a b n)=
      32*(Chime.top table z (List.replicate n false)+Chime.low false false a b+1)+1 := by
    change 32*(Bell.body table z 0 (a::b::List.replicate n false)+1)+1=_
    rw [Chime.score]
    rfl
  refine ⟨word false false n,word true true n,word false true n,word true true (n+2),
    zero table n,u,v,w,?_,?_,b⟩ <;>
    rw [age,age] <;>
    simp only [show Chime.low false false false false=192 from rfl,
      show Chime.low false false true true=1600 from rfl,
      show Chime.low false false false true=1622 from rfl] <;> omega

theorem hexMovie {p q w m z : Nat} (clock : m ∣ 64) (pos : 0<p)
    (width : 832*q≤w*p) (r s : Nat) (o : Int) (A : MovieTest z) :
    ¬(∀ x, Drift.Hex.reports x ↔ observe (allowed p q r s w) m o A (Ring.code.row x)) :=
  hex.noMovie (Nat.mod_eq_zero_of_dvd clock)
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans clock (by decide : 64 ∣ 768))) pos width r s o A

theorem bellMovie {p q w m z : Nat} (clock : m ∣ 64) (pos : 0<p)
    (width : 45760*q≤w*p) (r s : Nat) (o : Int) (A : MovieTest z) :
    ¬(∀ x, Queue.Filter.Mark table x ↔
      observe (allowed p q r s w) m o A (Bell.input table x)) :=
  (bell (Bell.program table)).noMovie
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans clock (by decide : 64 ∣ 45056)))
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans clock (by decide : 64 ∣ 704))) pos width r s o A

end Rule30.Transit.Bracket.Short