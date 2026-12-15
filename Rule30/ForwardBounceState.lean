import Rule30.ForwardBounceBell
import Rule30.ForwardBouncePhysical

/-!
At every command the front and the origin walker are live at a
single instant. During a write the front pair follows its rays
while the walker reacts to bells on the continuously moving rear
pair. Ready and the absolute master age occur only in the proof.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (data phase production)
open Queue.Echo (Test verdict)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardSlice (Device device)
open ForwardTandem (item instruction)

structure State where
  front : Desk
  slot : Nat

def Command (H : Search) (d : Nat) (B : Bells) (table : Device) (x y : State) :=
  ∃ bit a u, Read H x.front (some bit) a ∧ Pump B (item table x.slot bit) a.time u ∧
    y.front=coast d a u ∧ y.slot=(x.slot+1)%table.size

def Seen (H : Search) (test : Test) (x : State) :=
  ∃ b a, Read H x.front b a ∧ test x.slot b

def Tracks {p : Program} (O i : Nat) (Ready : Desk → Prop) (x : State) (v : Config p) :=
  x.slot=v.phase.val ∧ Ready x.front ∧
    ∃ n, v.phase=phase p (3*n) ∧ i≤level n v.tape ∧ O+x.front.time=date n v.tape

variable {O i d t u : Nat} {v z : Int} {B : Bells} {p : Program} {table : Device}
  {H : Search} {Ready : Desk → Prop} {x y y' : State} {c : Config p} {test : Test}

theorem Until.forward {r : Int} (h : Until B r t v u z) : t≤u := by
  induction h with
  | stop => exact Nat.le_refl _
  | next _ _ ih => omega

theorem Home.forward (h : Home t v u) : t≤u := by
  induction h with
  | stop => exact Nat.le_refl _
  | next _ _ ih => omega

theorem Align.forward (h : Align B t u) : t<u := by
  obtain ⟨_,_,_,_,a,b,c⟩ := h
  exact Nat.le_trans (Until.forward a) (Nat.le_trans (Nat.le_of_lt (Until.forward b)) c.forward)

theorem Write.forward {b : Bool} (h : Write B b t u) : t<u := by
  obtain ⟨_,_,_,_,_,_,a,b,c,e⟩ := h
  have := Until.forward a
  have := Until.forward b
  have := Until.forward c
  have := e.forward
  omega

theorem Pump.forward {w : Word} (h : Pump B w t u) : t≤u := by
  induction h with
  | done => exact Nat.le_refl _
  | put h _ ih => exact Nat.le_trans (Nat.le_of_lt h.forward) ih

theorem Command.unique (f : Follows O d H Ready)
    (h : Command H d B table x y) (g : Command H d B table x y') : y=y' := by
  obtain ⟨b,a,t,m,n,h,r⟩ := h
  obtain ⟨b',a',u,m',n',h',r'⟩ := g
  obtain ⟨e,rfl⟩ := m.unique f m'
  obtain rfl := Option.some.inj e
  obtain rfl := n.unique n'
  cases y
  cases y'
  exact (State.mk.injEq ..).mpr ⟨h.trans h'.symm,r.trans r'.symm⟩

theorem Tracks.read (h : Tracks O i Ready x c) (f : Follows O d H Ready) :
    ∃ a, Read H x.front c.tape.head? a := by
  obtain ⟨_,g,n,_,_,e⟩ := h
  cases v : c.tape with
  | nil =>
    rw [v] at e
    obtain ⟨a,r,_⟩ := f.endmark (late:=true) (n:=n) g e
    exact ⟨a,r⟩
  | cons b w =>
    rw [v] at e
    obtain ⟨a,r,_⟩ := f.pop (late:=true) (n:=n) (bit:=b) (w:=w) g e
    exact ⟨a,r⟩

theorem Tracks.seen (h : Tracks O i Ready x c) (f : Follows O d H Ready) :
    Seen H test x ↔ verdict test c := by
  obtain ⟨a,v⟩ := h.read f
  constructor
  · rintro ⟨_,_,r,g⟩
    rwa [(r.unique f v).1,h.1] at g
  intro g
  exact ⟨_,a,v,h.1.symm ▸ g⟩

theorem Tracks.next (h : Tracks O i Ready x c) (f : Follows O d H Ready)
    (s : Schedule B O (2^i)) (g : ¬halted c) :
    ∃ y, Command H d B (device p) x y ∧ Tracks O i Ready y (CTS.next c) := by
  obtain ⟨q,l,n,r,k,e⟩ := h
  cases c with
  | mk j w =>
    dsimp only at q r k e
    subst j
    cases w with
    | nil => exact False.elim (g rfl)
    | cons b w =>
      rw [level_pop] at k
      obtain ⟨a,m,u,j⟩ := f.pop (late:=true) (n:=n) (bit:=b) (w:=w) l e
      let v := production p (3*n) b
      obtain ⟨t,a',j',k'⟩ := pump s k j v
      have y := point_depth true (n+1) w
      have z := point_depth true (n+1) (w++v)
      rw [←j] at y
      change O+t=point true (n+1) (w++v) at j'
      rw [←j'] at z
      have live := f.move u y a'.forward z (deeper ..)
      have turn : CTS.next (Config.mk (phase p (3*n)) (b::w))=
          Config.mk (phase p (3*(n+1))) (w++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases b <;> simp [CTS.next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨coast d a t,(x.slot+1)%p.size⟩,⟨b,a,t,m,?_,rfl,rfl⟩,?_,live,n+1,rfl,k',j'⟩
      · rw [q,instruction];exact a'
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*n)

theorem Tracks.advance (h : Tracks O i Ready x c) (f : Follows O d H Ready)
    (s : Schedule B O (2^i)) (g : Command H d B (device p) x y) :
    Tracks O i Ready y (CTS.next c) := by
  have e : ¬halted c := by
    intro u
    obtain ⟨_,r⟩ := h.read f
    obtain ⟨_,_,_,z,_⟩ := g
    have v := (r.unique f z).1
    rw [u] at v
    contradiction
  obtain ⟨_,u,k⟩ := h.next f s e
  rw [g.unique f u]
  exact k

end Rule30.ForwardBounce
