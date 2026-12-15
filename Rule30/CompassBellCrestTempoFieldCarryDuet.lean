import Rule30.CompassBellCrestTempoFieldCarryEchoGeneral

/-! An autonomous inequality test for paired binary streams. Each block uses
six real Queue turns. The detector reads five short temporal windows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def test (r : Nat → Row) (t : Nat) :=
  Echo.edge r 1 (t-period*4) ∧ Echo.edge r 1 (t-period*3) ∧
    ¬Echo.edge r 1 (t-period*2) ∧ Echo.edge r 2 t


def wire (u v : Menu) : Menu := fun k =>
  if k%6<4 then decide (k%3=0) else
    if k%6=4 then u (k/6) else v (k/6)

def index (i : Nat) := 6*i+5
def stamp (i : Nat) := pulse (index i)
def packet (m : Menu) :=
  ∀i,m (6*i)=true ∧ m (6*i+1)=false ∧ m (6*i+2)=false ∧ m (6*i+3)=true

variable {u v m : Menu} {r : Nat → Row} {a : Bool} {k i t : Nat}

theorem formed (u v : Menu) : packet (wire u v) := by
  intro i
  unfold wire
  simp only [if_pos (show 6*i%6<4 by omega),if_pos (show (6*i+1)%6<4 by omega),
    if_pos (show (6*i+2)%6<4 by omega),if_pos (show (6*i+3)%6<4 by omega),
    decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem left (u v : Menu) (i : Nat) : wire u v (6*i+4)=u i := by
  rw [wire,if_neg (by omega),if_pos (by omega),show (6*i+4)/6=i by omega]

theorem right (u v : Menu) (i : Nat) : wire u v (index i)=v i := by
  rw [wire,index,if_neg (by omega),if_neg (by omega),show (6*i+5)/6=i by omega]

theorem pair (h : Pattern r (emits m a)) (l : 2≤k) :
    Echo.edge r 2 (pulse k) ↔ m (k-1)≠m k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 2+j=j+2 by omega,h.changed (by omega),Nat.add_sub_cancel,
    show j+2-1=j+1 by omega,emits,emits,Recur.state,Recur.state]
  cases Recur.state m a (j+1) <;> cases m (j+1) <;> cases m (j+2) <;> decide

theorem layout (h : Pattern r (emits m a)) (l : 5≤k) :
    test r (pulse k) ↔ m (k-4)=false ∧ m (k-3)=false ∧ m (k-2)=true ∧ m (k-1)≠m k := by
  rw [test,show pulse k-period*4=pulse (k-4) by unfold pulse period;omega,
    show pulse k-period*3=pulse (k-3) by unfold pulse period;omega,
    show pulse k-period*2=pulse (k-2) by unfold pulse period;omega,
    Echo.fresh h (by omega),Echo.fresh h (by omega),Echo.fresh h (by omega),pair h (by omega)]
  simp


theorem place {n : Menu} (p : packet m) (s : packet n) (l : 4≤k)
    (a : m (k-4)=false) (b : m (k-3)=false) (c : m (k-2)=true)
    (d : n (k-1)≠n k) : ∃i,k=index i := by
  let i := k/6
  rcases show k=6*i ∨ k=6*i+1 ∨ k=6*i+2 ∨ k=6*i+3 ∨ k=6*i+4 ∨ k=6*i+5 by
    unfold i;omega with q|q|q|q|q|q
  · rw [show k-3=6*(i-1)+3 by omega,(p _).2.2.2] at b
    contradiction
  · rw [show k-4=6*(i-1)+3 by omega,(p _).2.2.2] at a
    contradiction
  · rw [show k-1=6*i+1 by omega,q,(s _).2.1,(s _).2.2.1] at d
    contradiction
  · rw [show k-2=6*i+1 by omega,(p _).2.1] at c
    contradiction
  · rw [show k-2=6*i+2 by omega,(p _).2.2.1] at c
    contradiction
  exact ⟨i,q⟩

theorem reads (h : Pattern r (emits m a)) (p : packet m) (t : Nat) :
    test r t ↔ ∃i,t=stamp i ∧ m (6*i+4)≠m (index i) := by
  constructor
  · intro g
    obtain ⟨k,_,rfl⟩ := h.slots g.2.2.2
    have e := g.1.1
    have l : 5≤k := by unfold pulse period at e;omega
    obtain ⟨a,b,c,d⟩ := (layout h l).mp g
    obtain ⟨i,q⟩ := place p p (by omega) a b c d
    exact ⟨i,by rw [stamp,q],by rwa [show k-1=6*i+4 by unfold index at q;omega,q] at d⟩
  rintro ⟨i,rfl,d⟩
  rw [stamp,layout h (by unfold index;omega),show index i-4=6*i+1 by unfold index;omega,
    show index i-3=6*i+2 by unfold index;omega,
    show index i-2=6*i+3 by unfold index;omega,show index i-1=6*i+4 by unfold index;omega]
  exact ⟨(p i).2.1,(p i).2.2.1,(p i).2.2.2,d⟩

theorem decodes (h : Pattern r (emits (wire u v) a)) (t : Nat) :
    test r t ↔ ∃i,t=stamp i ∧ u i≠v i := by
  simp [reads h (formed u v),left,right]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
