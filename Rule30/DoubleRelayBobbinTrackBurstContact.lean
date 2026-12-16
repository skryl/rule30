import Rule30.DoubleRelayBobbinTrackBurstLoss
import Rule30.DoubleRelayBobbinTrackContactThree

/-! Misses here are actual Rule 30 dates. The contact witness uses
ordinary raw bits and the authenticated sequence of moving openings.
It still relies on that opening clock, not on a fixed column. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def Train (size d : Nat) (x : Row) (n : Nat) (miss : List Nat) :=
  ∃j,∀i,i<n → ∃t,Pulse size d x 4 (j+8*i) t ∧ date d x (j+8*i) t∉miss

variable {p : CTS.Program} {w : Word}
local notation "C" => CTS.initial p w
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)

theorem train_sound {n : Nat} {miss : List Nat} (g : Train p.size D X n miss) :
    ∃j,Burst C j n := by
  obtain ⟨j,h⟩ := g
  refine ⟨j,fun i hi => ?_⟩
  obtain ⟨t,e,_⟩ := h i hi
  exact e.1.pulse.mp e

theorem Open.identify {n m t u : Nat} (o : Open p.size D X n t)
    (z : Open p.size D X m u) (e : date D X n t=date D X m u) : n=m := by
  rcases Nat.lt_trichotomy n m with h|h|h
  · exact False.elim ((Nat.ne_of_lt (o.chronological z h)) e)
  · exact h
  exact False.elim ((Nat.ne_of_lt (z.chronological o h)) e.symm)

theorem losses (miss : List Nat) :
    ∃loss : List Nat,loss.length≤miss.length ∧
      ∀n t,Open p.size D X n t → date D X n t∈miss → n∈loss := by
  induction miss with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨loss,u,h⟩ := ih
    by_cases g : ∃n t,Open p.size D X n t ∧ date D X n t=x
    · obtain ⟨n,t,o,d⟩ := g
      refine ⟨n::loss,by simpa using u,?_⟩
      intro k r a hkr
      rcases List.mem_cons.mp hkr with e|e
      · exact List.mem_cons.mpr (.inl (a.identify o (e.trans d.symm)))
      exact .tail _ (h _ _ a e)
    refine ⟨loss,by rw [List.length_cons];omega,?_⟩
    intro k r a hkr
    rcases List.mem_cons.mp hkr with e|e
    · exact False.elim (g ⟨k,r,a,e⟩)
    exact h _ _ a e

theorem train {n : Nat} {miss : List Nat}
    (h : ∀loss : List Nat,loss.length≤miss.length → Burst.Report C n loss) :
    Train p.size D X n miss := by
  obtain ⟨loss,u,g⟩ := losses (p:=p) (w:=w) miss
  obtain ⟨j,b,a⟩ := h loss u
  refine ⟨j,fun i hi => ?_⟩
  obtain ⟨t,e⟩ := pulse.mpr (b i hi)
  exact ⟨t,e,fun d => a _ hi (g _ _ e.1 d)⟩

end Rule30.DoubleRelay.Bobbin.Track.Contact

namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable {α : Type} (a : Alphabet α) (c : Controller α)

def protectedInput (w : List α) (d : Nat) := Weave.input (a.protectedWord c w d)

theorem burst_train {w : List α}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀i,iterateSource (step c) w i≠[] → Ready c (iterateSource (step c) w i))
    (hw : w≠[]) (d : Nat) (miss : List Nat)
    (budget : miss.length<3*(d+w.length+1)) :
    let p := Shape.table (a.program c)
    Contact.Train 8 (Queue.data p).length ((Queue.code p).row (a.protectedInput c w d))
      a.threshold miss ↔ Halts (step c) (·=[]) w := by
  intro p
  change Contact.Train p.size _ _ _ _ ↔ _
  constructor
  · intro g
    obtain ⟨_,b⟩ := Contact.train_sound g
    have h := (a.burst_protected c ne safe hw d [] (by simp))
    exact h.mp ⟨_,b,by simp⟩
  intro g
  apply Contact.train
  intro loss l
  exact (a.burst_protected c ne safe hw d loss (by omega)).mpr g

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
