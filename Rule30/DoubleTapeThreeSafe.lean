import Rule30.DoubleTapeThreeCycle

/-!
A fixed contiguous delimiter. A match forces a genuine key 1 followed
by n key 0 turns. No interior can match another delimiter. In particular
two real delimiters at most 808n+1 ticks apart exclude spurious hits
throughout the open interval, with no assumptions about its interior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
open Ruler Routing.Op
set_option Elab.async false

def word : Script := fun j => if j=0 then 1 else 0
def size (n : Nat) := 404*(n+1)
def Mark (n : Nat) (x : Row) := Pins (shift x (-2)) (size n) (Three.tape word 0)
def Here (n : Nat) (x : Row) (q : State) := Mark n x ∧ Mode x q

def target (j : Int) := if j< -2 then Three.tape word 0 (j+2)
  else (raw 0).testBit (j+2).toNat

private def window (w : Nat) : Detector :=
  ⟨-2-↑w,List.ofFn (fun i : Fin (w+2) =>
    target (-2-↑w+i.val)),by simp⟩

variable {x y : Row} {i j n t u : Nat} {q r : State} {p : Cycle.Stream}

private theorem window_hit (w : Nat) : (window w).fires x ↔
    Pins (shift x (-2)) w (Three.tape word 0) ∧ Mode x 0 := by
  constructor
  · intro h
    have e (j : Int) (lo : -2-↑w≤j) (hi : j<0) : x j=target j := by
      have v := h ⟨(j+2+↑w).toNat,by simp [window];omega⟩
      simp only [window,List.get_eq_getElem,List.getElem_ofFn] at v
      rwa [show (-2:Int)-↑w+↑(j+2+↑w).toNat=j by omega] at v
    have z : Fits x (-2) 2 (raw 0) := by
      intro i hi
      rw [e _ (by omega) (by omega),target,if_neg (by omega),
        show (-2+↑i+2:Int).toNat=i by omega]
    refine ⟨?_,z,?_⟩
    case refine_2 => rw [show age 0=0 by rfl,Ruler.origin];exact z
    intro j lo hi
    rw [shift,e _ (by omega) (by omega),target,if_pos (by omega),
      show j+ -2+2=j by omega]
  rintro ⟨a,b⟩ j
  have lt := j.isLt
  simp only [window,List.length_ofFn] at lt
  simp only [window,List.get_eq_getElem,List.getElem_ofFn,target]
  split
  · have e := a (-2-↑w+j.val+2) (by omega) (by omega)
    rwa [shift,show (-2:Int)-↑w+j.val+2+ -2= -2-↑w+j.val by omega] at e
  have e := b.now (j.val-w) (by change _<2;omega)
  rwa [show (-2:Int)+↑(j.val-w:Nat)= -2-↑w+j.val by omega,
    show j.val-w=(-2-↑w+j.val+2:Int).toNat by omega] at e


def alarm (n : Nat) := window (size n)

theorem hit : (alarm n).fires x ↔ Here n x 0 := window_hit _

theorem Here.hits (h : Here n x q) : (alarm n).fires x ↔ q=0 := by
  rw [hit]
  exact ⟨fun a => h.2.unique a.2.now,fun v => v ▸ h⟩

theorem Here.complete (h : Here n x q) :
    ∃ y, Live y word 0 q ∧ ∀ j : Int, -2-↑(size n)≤j → x j=y j := by
  let y : Row := fun j => if j< -2 then Three.tape word 0 (j+2) else x j
  refine ⟨y,⟨?_,h.2.copy (fun _ _ => if_neg (by omega))⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=Three.tape word 0 (j+ -2+2) from if_pos (by omega),
      show j+ -2+2=j by omega]
  intro j lo
  unfold y
  split
  · have a := h.1 (j+2) (by omega) (by omega)
    rwa [shift,show j+2+ -2=j by omega] at a
  rfl

theorem Here.first (h : Here n x q) : Drive x 1 := by
  obtain ⟨y,a,e⟩ := h.complete
  intro j lo hi
  rw [e j (by unfold size;omega)]
  exact a.lower.drive j lo hi

theorem Here.gap (h : Here n x q) (k : Here n (run x t) r) (lt : t≤404*n) : t=0 := by
  obtain ⟨y,a,e⟩ := h.complete
  have d : Drive (run y t) 1 := by
    intro j lo hi
    have v := Ruler.same e t (j-↑t) (by unfold size;omega)
    rw [frame,frame,Int.sub_add_cancel] at v
    exact v.symm.trans (k.first j lo hi)
  obtain ⟨m,rfl,b⟩ := a.clock.mp d
  by_cases z : m=0
  · simp [z]
  simp [word,z] at b

theorem Here.exact (h : Here n x q) (k : Here n (run x u) r)
    (close : u≤808*n+1) (lt : t<u) :
    (alarm n).fires (run x t) ↔ t=0 ∧ q=0 := by
  by_cases z : t=0
  · subst t
    simpa [run] using h.hits
  rw [hit]
  constructor
  · intro a
    by_cases early : t≤404*n
    · exact (z (h.gap a early)).elim
    have b : Here n (run (run x t) (u-t)) r := by
      rwa [←run_add,show t+(u-t)=u by omega]
    have := a.gap b (by omega)
    omega
  exact fun a => (z a.1).elim

private theorem same (s : Script)
    (v : ∀ k, k<n → p (i+k)=.key (s (j+k))) :
    Pins (Cycle.tape p i) (404*n) (Three.tape s j) := by
  induction n generalizing i j with
  | zero => intro a lo hi;omega
  | succ n ih =>
    have f := ih (i:=i+1) (j:=j+1) (fun k lt => by
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm 1 k];exact v _ (by omega))
    have a : p i=.key (s j) := v 0 (by omega)
    intro b lo hi
    rw [Cycle.supply p i b hi,a,Three.tape.supply s j b hi]
    exact Three.make.pins (s j) f b (by omega) hi

theorem ofReady (h : Cycle.Ready p i x q)
    (e : ∀ j, j≤n → p (i+j)=.key (word j)) : Here n x q := by
  refine ⟨?_,h.2⟩
  have a := same (p:=p) (i:=i) (j:=0) (n:=n+1) word (fun k lt => by
    rw [Nat.zero_add];exact e _ (by omega))
  exact fun j lo hi => (h.1 j hi).trans (a j lo hi)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
