import Rule30.CompassBellCrestSplitBody

/-!
Translate a complete token block to actual binary cyclic tag
steps and preserve both the exact command number and the
absence of any earlier report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Pulse (Word)
open Plan (Target)
open Aligned (roots after)

def initial (u : Word) := CTS.initial target.prog u
def state (u : Word) := iterateSource CTS.next (initial u)
def Before (u : Word) (k : Nat) := ∀ j<k,¬target.marked (state u j)
def First (u : Word) (k : Nat) := Before u k ∧ target.marked (state u k)
def Silent (u : Word) := ∀ k,¬target.marked (state u k)
def Trip (u : Word) (k : Nat) (v : Word) := state u k=initial v ∧ Before u k

variable {u v w : Word} {k j : Nat}

theorem advance (u : Word) (i : Nat) : state u (i+1)=CTS.next (state u i) :=
  Chain.plus (p:=target) _ _ 1

theorem trip (b : Block start start u v) : Trip u u.length v := by
  have g := target.pass_spec (target.start u)
  rw [target.source_start] at g
  have e : roots target (target.start u)=Aligned.colours target start u := by
    rw [roots,Target.start,Plan.erase_pack];rfl
  have z : after target (target.start u)=start := by
    rw [Aligned.sourcePhase,Target.start,Plan.erase_pack]
    exact b.1
  have t := Chain.output target (target.start u)
  rw [e,b.2.2] at t
  constructor
  · apply Eq.trans g.1
    change CTS.Config.mk (after target (target.start u)) (target.source
      (target.advance (target.start u))).tape=_
    rw [z,t];rfl
  intro i l a
  have m := g.2.mpr ⟨i,l,a⟩
  rw [Aligned.reports,e] at m
  exact b.2.1 m

theorem Trip.later (h : Trip u k v) (j : Nat) : state u (k+j)=state v j := by
  rw [state,Chain.plus (p:=target),show iterateSource CTS.next _ k=_ from h.1];rfl

theorem Trip.extend (h : Trip u k v) (e : Before v j) : Before u (k+j) := by
  intro i l
  by_cases g : i<k
  · exact h.2 i g
  rw [show i=k+(i-k) by omega,h.later]
  exact e _ (by omega)

theorem Trip.join (h : Trip u k v) (e : Trip v j w) : Trip u (k+j) w :=
  ⟨(h.later j).trans e.1,h.extend e.2⟩

theorem Trip.arrive (h : Trip u k v) (e : First v j) : First u (k+j) :=
  ⟨h.extend e.1,by rw [h.later];exact e.2⟩

theorem Trip.silent (h : Trip u k v) (e : Silent v) : Silent u := by
  intro j
  by_cases g : j<k
  · exact h.2 j g
  rw [show j=k+(j-k) by omega,h.later]
  exact e _

theorem endless (v : Word) (h : 0<v.length) : Silent (body v) := by
  intro i
  induction i using Nat.strongRecOn generalizing v with
  | ind i ih =>
    have e := trip (growing v)
    by_cases g : i<(body v).length
    · exact e.2 i g
    rw [show i=(body v).length+(i-(body v).length) by omega,e.later]
    exact ih _ (by rw [bodySize] at *;omega) _ (by rw [growth];omega)

theorem terminal (v : Word) : First (tape 0 [false] v) 15 := by
  let a := C++[false,false,false]
  let b := List.replicate 14 false++U++G++body v
  have z : tape 0 [false] v=a++true::b := by
    simp only [tape,Nat.pow_zero,copies,List.append_nil,pair,symbol,Bool.false_eq_true,
      if_false,Bool.not_false,if_true,a,b,D,token,List.append_assoc]
    rfl
  rw [z]
  exact Chain.last target start a b (by unfold a;decide +kernel) (by unfold a;decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
