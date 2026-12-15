import Rule30.CompassSirenStored

/-!
A visit is a chain of complete physical Queue events. Its
time is measured in ordinary Rule 30 ticks. This definition
contains no source transitions or supplied delay function.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)

def Visit (p : Program) : Row → Nat → Nat → Prop
  | _,0,t => t=0
  | x,m+1,t =>
    let d := (Queue.data p).length
    ∃ a u, Queue.Event p.size d x false a ∧
      Visit p (frame x (Queue.ticks d x a)) m u ∧ t=Queue.ticks d x a+u

variable {p : Program} {c : Config p} {x : Row} {m t : Nat}

theorem sound (s : Queue.State c x) (h : Visit p x m t) :
    m≤t ∧ Queue.State (after c m) (frame x t) := by
  induction m generalizing t c x with
  | zero =>
    rw [Visit] at h
    rw [h,Ruler.origin]
    exact ⟨Nat.le_refl _,s⟩
  | succ n ih =>
    rw [Visit] at h
    obtain ⟨a,u,e,g,rfl⟩ := h
    have b := Queue.guarded s e
    obtain ⟨v,k⟩ := ih b.2 g
    have := Queue.minimum (Queue.data p).length x a
    rw [Ruler.add]
    exact ⟨by omega,k⟩

theorem unique (s : Queue.State c x) (h : Visit p x m t)
    {z : Nat} (g : Visit p x m z) : t=z := by
  induction m generalizing t z c x with
  | zero => exact Eq.trans h (Eq.symm g)
  | succ n ih =>
    rw [Visit] at h g
    obtain ⟨a,u,e,f,rfl⟩ := h
    obtain ⟨b,v,j,k,rfl⟩ := g
    obtain ⟨_,_,_,w,_,_⟩ := Queue.command s
    have eq := ((w ..).mp e).2.trans ((w ..).mp j).2.symm
    subst b
    rw [ih (Queue.guarded s e).2 f k]

theorem freeze (a : c.tape=[]) (k : Nat) : after c k=c := by
  obtain ⟨q,w⟩ := c
  change w=[] at a
  subst w
  induction k with
  | zero => rfl
  | succ n ih => exact ih

theorem complete (s : Queue.State c x) (h : (after c m).tape≠[]) :
    ∃ t, Visit p x m t := by
  induction m generalizing x c with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨b,a,_,k,g,f⟩ := Queue.command s
    cases b with
    | false =>
      obtain ⟨t,v⟩ := ih (f rfl) h
      exact ⟨_,a,t,(k ..).mpr ⟨rfl,rfl⟩,v,rfl⟩
    | true =>
      have e : c.tape=[] := g.mp rfl
      rw [freeze e] at h
      contradiction

theorem lastStep (s : Queue.State c x) (h : Visit p x m t)
    {a : Nat} (f : Queue.Event p.size (Queue.data p).length (frame x t) false a) :
    Visit p x (m+1) (t+Queue.ticks (Queue.data p).length (frame x t) a) := by
  induction m generalizing x c t with
  | zero =>
    rw [Visit] at h
    rw [h,Ruler.origin] at f ⊢
    exact ⟨a,0,f,rfl,by omega⟩
  | succ n ih =>
    rw [Visit] at h
    obtain ⟨k,u,e,g,rfl⟩ := h
    rw [Ruler.add] at f ⊢
    exact ⟨k,_,e,ih (Queue.guarded s e).2 g f,Nat.add_assoc ..⟩

def install (p : Target) : Encoding where
  left := (Queue.code (target p).prog).left
  right := (Queue.code (target p).prog).right
  start w := (Queue.code (target p).prog).start (encode w)
  data w := (Queue.code (target p).prog).data (encode w)

def input (p : Target) (w : Word) := (install p).row w

theorem ready (p : Target) (w : Word) :
    Queue.State (start p w) (input p w) := Queue.ready _ _

theorem visit (p : Target) (w : Word) (m t : Nat)
    (h : Visit (target p).prog (input p w) m t) :
    Stored (Queue.panel (target p).prog) (frame (input p w) t) ↔
      ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) := by
  rw [stored (sound (ready p w) h).2,onset]

end Rule30.Rotor.Front.Pair.Compass.Siren
