import Rule30.ForwardLoomLoad

/-!
The active part of the installation writes a choice once at each fresh
collision. Later passages see a fixed delay circuit, irrespective of
the number of copies of the pulse. There is no rotating phase register.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

/-- The post and incoming trace describe occurrences. The stored data
choice is the Boolean b, sampled just once on the activation burst.
The slot may be carried along the activation itself. -/
structure Relay (p : Program) (w : Word) where
  post : Post p w
  phase : Fin p.size
  x : Burst
  b : Bool
  sampled : Select x b

namespace Relay

variable {p : Program} {w u : Word} {r v z : Relay p w} {q : Config p} {n : Nat}

def slot (r : Relay p w) : Fin p.size :=
  ⟨(r.phase.val+1)%p.size,Nat.mod_lt _ p.positive⟩

def production (r : Relay p w) := if r.b then p.rules r.phase else []

def output (r : Relay p w) := advance (emit r.production r.x)

/-- Initialization designates the terminal of the Wave scan as the
first relay. Its initial burst was received on the activation itself,
even before its type was known from the next arrival. -/
def Start (r : Relay p w) :=
  Boot r.post r.x ∧ r.phase=⟨0,p.positive⟩

structure Pass (r v : Relay p w) : Prop where
  carrier : r.post.Gate v.post 1
  timing : v.x=r.output
  phase : v.phase=r.slot

/-- A ghost list is used in the proof only. Slots before n are all
earlier consumptions, and the suffix starting at n is the tape.
After emptying, the remaining installed instructions see only zero. -/
structure Reads (r : Relay p w) (n : Nat) (u : Word) (q : Config p) : Prop where
  source : r.post.End w.length ∨ Begin p w r.post.rank (r.post.time 0)
  phase : q.tape≠[] → r.phase=q.phase
  data : r.x=train u n
  rest : u.drop n=q.tape
  prior : n≤r.post.rank
  history : u.length≤r.post.rank*unit p

theorem same (h : r.post=v.post) (a : r.phase=v.phase) (x : r.x=v.x)
    (s : r.x=train u n) : r=v := by
  have y := r.sampled
  have z := v.sampled
  rw [s,select] at y
  rw [←x,s,select] at z
  have e : r.b=v.b := y.symm.trans z
  cases r;cases v
  simp only at h a x e
  subst_vars
  rfl

theorem boot (p : Program) (w : Word) : ∃ r : Relay p w, r.Start := by
  obtain ⟨d,_,g,_,rfl⟩ := ForwardLoom.boot p w
  exact ⟨⟨d,⟨0,p.positive⟩,_,_,select.mpr rfl⟩,g,rfl⟩

theorem Start.unique (a : r.Start) (b : v.Start) : r=v := by
  obtain ⟨g,f⟩ := a.1.unique b.1
  exact same g (a.2.trans b.2.symm) f a.1.endPoint.2

theorem Start.reads (a : r.Start) : r.Reads 0 w (CTS.initial p w) := by
  obtain ⟨g,f⟩ := a.1.endPoint
  refine ⟨.inl g,fun _ => a.2,f,rfl,Nat.zero_le _,?_⟩
  have := g.rank
  have := Nat.le_mul_of_pos_right r.post.rank (positive p)
  omega

theorem Reads.head (h : r.Reads n u q) : r.b=q.tape.head?.getD false := by
  have z := r.sampled
  rw [h.data,select] at z
  rw [←h.rest,List.head?_drop,z]

theorem Reads.put (h : r.Reads n u q) :
    (CTS.next q).tape=q.tape.tail++r.production := by
  rw [production,h.head]
  cases k : q.tape with
  | nil => simp [CTS.next,k]
  | cons b v =>
    rw [h.phase (by rw [k];simp)]
    cases b <;> simp [CTS.next,k]

theorem Reads.suffix (h : r.Reads n u q) :
    (u++r.production).drop (n+1)=(CTS.next q).tape := by
  rw [h.put]
  by_cases g : q.tape=[]
  · have a : r.production=[] := by simp [production,h.head,g]
    rw [a,List.append_nil,List.append_nil,←List.tail_drop,h.rest]
  have e : n<u.length := by
    by_cases z : u.length≤n
    · exact False.elim (g (h.rest.symm.trans (List.drop_eq_nil_of_le z)))
    omega
  rw [List.drop_append_of_le_length e,←List.tail_drop,h.rest]

theorem Reads.turn (h : r.Reads n u q) (b : (CTS.next q).tape≠[]) :
    r.slot=(CTS.next q).phase := by
  by_cases a : q.tape=[]
  · simp [CTS.next,a] at b
  simp only [slot,h.phase a]
  cases k : q.tape with
  | nil => contradiction
  | cons b v => simp [CTS.next,k]

theorem Reads.outputs (h : r.Reads n u q) :
    r.output=train (u++r.production) (n+1) := by
  rw [output,h.data,append,rotate]

theorem Reads.width (h : r.Reads n u q) :
    (u++r.production).length≤(r.post.rank+1)*unit p := by
  rw [List.length_append,Nat.succ_mul]
  apply Nat.add_le_add h.history
  unfold production
  split
  · exact budget p _
  exact Nat.zero_le _

theorem Reads.fits (h : r.Reads n u q) : Fits r.post r.output := by
  intro i z
  rw [h.outputs]
  have := Nat.le_mul_of_pos_right (r.post.rank+1) (positive p)
  have := h.prior
  have := h.width
  exact over (by omega) (by omega)

theorem Reads.done (h : r.Reads n u q) (g : n<i) : latch r.x i=r.b := by
  have e := r.sampled
  rw [h.data] at e ⊢
  exact stable e g

theorem Reads.nextBurst (h : r.Reads n u q) :
    tick p (r.post.time 0) (station p r.post.rank) n<
      tick p (r.post.time 1) (station p r.post.rank) 0 :=
  prompt r.post _ (Nat.le_trans h.prior (Nat.le_trans (Nat.le_succ _)
    (Nat.le_mul_of_pos_right _ (positive p))))

end Relay

end Rule30.ForwardLoom
