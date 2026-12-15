import Rule30.CopperGuardColumn
import Rule30.CompassSirenGate

/-!
The physical test applies to every marked cyclic tag source.
Its qualifications are a genuine Queue event, the old end and
the first later clearance there at offset one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (Panel limit production)
open CTS (Config initial next)
open Plan (Target)
open Ruler (frame)
open Seal (state)
open Siren (First after add plain earliest Extent extent sound)

theorem reaches (p : Target) (j : Nat) (w : Word) (i : Nat) (h : First p (state p j w) i) :
    ∃ v, after (state p j w) i=state p (j+i) (true::v) ∧
      after (packet p j (plain w)) (4*i)=packet p (j+i) (some true::plain v) := by
  induction i generalizing j w with
  | zero =>
    have f : w.head?=some true := h.1.2
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain rfl := Option.some.inj f
      exact ⟨w,rfl,rfl⟩
  | succ i ih =>
    cases w with
    | nil =>
      have f := h.1
      rw [after,Seal.frozen] at f
      simp [Target.marked,state] at f
    | cons b w =>
      have g : ¬p.marked (state p j (b::w)) := h.2 0 (by omega)
      have k : First p (state p (j+1) (w++Bell.emit p j b)) i := by
        rw [←Seal.consume]
        exact ⟨h.1,fun n a => h.2 (n+1) (by omega)⟩
      obtain ⟨v,e,f⟩ := ih _ _ k
      rw [show j+(i+1)=j+1+i by omega,show 4*(i+1)=4+4*i by omega,add _ 4,regular _ _ _ _ g]
      refine ⟨v,?_,f⟩
      rw [after,iterateSource,Seal.consume];exact e

theorem generated (p : Target) (w : Word) (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (start p w) (4*i+3)=state (target p) (4*i+3) (true::encode v) ∧
      Bell.emit (target p) (4*i+3) true=flag := by
  rw [Seal.begin] at h
  obtain ⟨v,e,f⟩ := reaches p 0 w i h
  rw [Nat.zero_add] at e f
  have hit := h.1
  rw [e] at hit
  rw [source,add,f,bare,data,Siren.signal hit]
  exact ⟨v,rfl,rfl⟩

def install (p : Target) : Encoding where
  left := (Queue.code (target p).prog).left
  right := (Queue.code (target p).prog).right
  start w := (Queue.code (target p).prog).start (encode w)
  data w := (Queue.code (target p).prog).data (encode w)

def input (p : Target) (w : Word) := (install p).row w

theorem ready (p : Target) (w : Word) :
    Queue.State (start p w) (input p w) := Queue.ready _ _

def At (p : Target) (w : Word) (m t : Nat) := Siren.Visit (target p).prog (input p w) m t

def Response (q : Panel) (x : Row) (k d : Nat) :=
  q.First x (q.clear (k+1)) d ∧
    run (q.after x d) (Copper.lag q (k+1)) (Copper.site q (k+1))=true

theorem decides (p : Target) (q : Panel) (j : Nat) (u : Word)
    (i : (target p).Phase) (b : Bool) :
    let v := if b then (target p).prog.rules i else []
    (∃ t, Response q (q.deck j (u++v)) (limit j u) t) ↔ v=flag := by
  intro v
  have first := (nextClear q j u v).1
  have bit := (channel q j u v (outputs p i b)).2
  constructor
  · rintro ⟨t,g,h⟩
    rw [q.firstUnique g first] at h
    exact bit.mp h
  exact fun h => ⟨_,first,bit.mpr h⟩

def Fired (p : Target) (x : Row) :=
  let a := (target p).prog
  let q := Queue.panel a
  ∃ j b t k n u, q.Pop x j (some b) t ∧
    Extent q (q.after x t) (j+3) k ∧
    Queue.Event a.size (Queue.data a).length x false n ∧
    Response q (q.after x n) k u

def Output (p : Target) (c : Config (target p).prog) :=
  match c.tape with
  | [] => []
  | b::_ => if b then (target p).prog.rules c.phase else []

theorem trigger (p : Target) (j : Nat) (b : Bool) (w : Word) :
    let a := (target p).prog
    Fired p (Queue.install a j (b::w)) ↔ production a j b=flag := by
  let a := (target p).prog
  let q := Queue.panel a
  let x := Queue.install a j (b::w)
  have pop : q.Pop x j (some b) (Queue.skip j b) := q.symbol ..
  have y : q.after x (Queue.skip j b)=q.deck (j+3) w := q.advance ..
  have z : q.after x (Queue.cost a j b w)=
      q.deck (j+3) (w++production a j b) := Queue.result ..
  have f : (∃ u, Response q (q.after x (Queue.cost a j b w)) (limit (j+3) w) u) ↔
      production a j b=flag := by
    rw [z]
    exact decides p q _ _ (Queue.phase a j) _
  constructor
  · rintro ⟨l,c,t,k,n,u,d,e,g,h⟩
    obtain ⟨rfl,_,rfl⟩ := q.uniquePop pop d
    obtain ⟨_,rfl⟩ := (Queue.step ..).mp g
    rw [y,extent] at e
    subst k
    exact f.mp ⟨u,h⟩
  intro h
  obtain ⟨u,g⟩ := f.mpr h
  refine ⟨j,b,_,_,_,u,pop,?_,(Queue.step ..).mpr ⟨rfl,rfl⟩,g⟩
  rw [y,extent]

theorem issued (p : Target) (c : Config (target p).prog) (x : Row)
    (s : Queue.State c x) : Fired p x ↔ Output p c=flag := by
  obtain ⟨j,a,rfl⟩ := s
  cases c with
  | mk i v =>
    dsimp only at a
    subst i
    cases v with
    | nil =>
      constructor
      · rintro ⟨_,_,_,_,_,_,_,_,g,_⟩
        have := ((Queue.last ..).mp g).1
        contradiction
      intro h;contradiction
    | cons b w => exact trigger p j b w

theorem suffix (p : Target) (c : Config (target p).prog) (f : Output p c=flag) :
    Has (next c).tape none := by
  cases c with
  | mk i v =>
    cases v with
    | nil => contradiction
    | cons b w =>
      cases b with
      | false => contradiction
      | true =>
        change (target p).prog.rules i=flag at f
        change Has (w++(target p).prog.rules i) none
        rw [f]
        exact ⟨w.length,by rw [sees,List.drop_left];rfl⟩

theorem prior (p : Target) (w : Word) (m t : Nat)
    (g : At p w m t) (f : Fired p (frame (input p w) t)) :
    ∃ i, 4*i+3≤m ∧ p.marked (after (initial p.prog w) i) := by
  have d := (issued p _ _ (sound (ready p w) g).2).mp f
  have b : Has (after (start p w) (m+1)).tape none := by
    rw [add]
    exact suffix p _ d
  obtain ⟨i,k,h⟩ := (onset p w (m+1)).mp b
  exact ⟨i,by omega,h⟩

theorem firstGate (p : Target) (w : Word) (i : Nat) (h : First p (initial p.prog w) i) :
    (∃ t, At p w (4*i+3) t ∧ Fired p (frame (input p w) t)) ∧
    (∀ m<4*i+3, ∀ t, At p w m t → ¬Fired p (frame (input p w) t)) := by
  obtain ⟨v,a,b⟩ := generated p w i h
  obtain ⟨t,r⟩ := Siren.complete (ready p w) (m:=4*i+3) (by rw [a];exact List.cons_ne_nil _ _)
  refine ⟨⟨t,r,(issued p _ _ (sound (ready p w) r).2).mpr ?_⟩,?_⟩
  · rw [a];exact b
  intro m mt u k f
  obtain ⟨j,d,g⟩ := prior p w m u k f
  exact h.2 _ (by omega) g

theorem detectsGate (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
    ∃ m t, At p w m t ∧ Fired p (frame (input p w) t) := by
  constructor
  · intro h
    obtain ⟨i,g⟩ := (earliest ..).mp h
    exact ⟨_,(firstGate p w i g).1⟩
  rintro ⟨m,t,a,f⟩
  obtain ⟨i,_,g⟩ := prior p w m t a f
  exact ⟨i,g⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
