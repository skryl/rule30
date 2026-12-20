import Rule30.TrackSpoolHeraldEarly
import Rule30.DoubleRelayBobbinTrackSuccession

/-!
On any infinite marked computation, every low turn starts with
one and every high turn starts with two ones. This invariant also
holds for other nonempty payloads beginning with one when the
monitor never reports and the input has the same first mark.
-/
namespace Rule30.TrackSpool.Herald
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track Mode
set_option Elab.async false
set_option maxHeartbeats 650000

def Clean (P : Word) (s : Weave.State) :=
  ¬Weave.Stops (Track.machine P).compile s ∧
  ¬Rings armed (Weave.start (Track.machine P).compile s) ∧ s.2[0]?=some true

variable {P : Word} {s : Weave.State}

theorem headTrue {v : Word} (h : v[0]?=some true) : ∃t,v=true::t :=
  List.head?_eq_some_iff.mp ((List.head?_eq_getElem? (l:=v)).trans h)

theorem two (n : P≠[]) (h : Clean P s) (p : s.1=true) :
    ∃t,s.2=true::true::t := by
  obtain ⟨q,v⟩ := s
  change q=true at p
  subst q
  have l := Triple.large h.1
  obtain ⟨u,rfl⟩ := headTrue (v:=v) h.2.2
  change 2≤(true::u).length at l
  cases u with
  | nil => simp at l
  | cons b u =>
    cases b
    · exact False.elim (h.2.1 ⟨_,high P n true false u⟩)
    exact ⟨_,rfl⟩

theorem nextClean (p : P[0]?=some true) (h : Clean P s) :
    Clean P ((Track.machine P).turn s) := by
  obtain ⟨r,t⟩ := s
  have n : P≠[] := by intro e;rw [e] at p;contradiction
  have k := Weave.step (Track.machine P).compile (r,t)
  rw [Weave.Machine.exactly] at k
  have z := mt (shift armed _ (Weave.cost (Track.machine P).compile (r,t))).mpr h.2.1
  rw [k] at z
  refine ⟨Triple.future h.1,?_⟩
  cases r
  · obtain ⟨v,rfl⟩ := headTrue (v:=t) h.2.2
    have g := low P (s:=armed) (u:=true::v) (by decide) (by simp)
    rw [cfg,cost] at g
    rw [g] at z
    exact ⟨z,by rw [halve];cases v <;> rfl⟩
  obtain ⟨v,e⟩ := two n h rfl
  change t=true::true::v at e
  subst t
  have g := high P n true true v
  rw [cfg,cost] at g
  rw [g] at z
  refine ⟨z,?_⟩
  rw [substitute]
  have e : thin (true::v)=true::thin v.tail := by cases v <;> rfl
  change ((thin (true::v)).flatMap (emit P))[0]?=some true
  rw [e,List.flatMap_cons,show emit P true=P from rfl,
    List.getElem?_append_left (List.length_pos_iff.mpr n),p]

variable {α : Type} (a : Alphabet α) (c : Controller α)
  (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  {w : List α} {u : Word}

theorem front (f : Frames a c w u) : u[0]?=some true := by
  obtain ⟨v,_,rfl⟩ := f
  rw [Alphabet.raw,Alphabet.tape_cons,Alphabet.block_junk,
    List.getElem?_append_left (List.length_pos_iff.mpr (Switch.Command.present a c)),starts]

include ne in
theorem never (safe : Weave.Counter.Safe c w) (f : Frames a c w u)
    (no : ¬Halts (Track.step c) (·=[]) w) : Clean (a.program c) (false,u) :=
  ⟨mt (exhaustion a c ne safe f).mp no,
    mt (sound a c ne safe f (s:=armed) (by decide)) no,front a c f⟩

end Rule30.TrackSpool.Herald
