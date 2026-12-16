import Rule30.CopperGuardTwoCause
import Rule30.CompassQueueMaskSearch

/-!
An executable finite search at each mask length, followed by a
proved terminating unbounded search on length. Only the width is
supplied to this search. No source program is run by the test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Mask (masks listed tape)

def beginAt (n : Nat) := deadline n+2^rank n
def whenAt (m : Nat) (c : Queue.Mask.Trial) := beginAt (m*c.mask.length)+c.offset
def atTime (m : Nat) (c : Queue.Mask.Trial) (w : Word) :=
  q.after (q.deck 0 (data (tape w c.mask))) (whenAt m c) (q.tap (rank (m*c.mask.length)))

def Valid (m : Nat) (c : Queue.Mask.Trial) :=
  true∈c.mask ∧ ∀ w : Word, w.length=m → atTime m c w=vote w

def check (m : Nat) (c : Queue.Mask.Trial) :=
  c.mask.contains true && (masks m).all fun w => atTime m c w==vote w

theorem widths (m : Nat) (w : Word) : w∈masks m ↔ w.length=m := by
  constructor
  · induction m generalizing w with
    | zero => simp [masks]
    | succ m ih =>
      intro h
      obtain ⟨u,d,e⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl <;> rw [List.length_cons,ih _ d]
  rintro rfl
  exact listed _

theorem checked (m : Nat) (c : Queue.Mask.Trial) : check m c=true ↔ Valid m c := by
  simp [check,Valid,List.all_eq_true,widths]

def batch (m h : Nat) : List Queue.Mask.Trial :=
  (masks h).flatMap fun u =>
    (List.range (2^rank (m*h)*2)).map (fun a => ⟨u,a⟩)

def trial (m h : Nat) := (batch m h).find? (check m)

theorem terminates (m : Nat) (e : 0<m) :
    ∃ h, (trial m h).isSome=true := by
  obtain ⟨u,D,p,l,h⟩ := chooseOn m e
  let n := m*u.length
  let a := D-beginAt n
  let c : Queue.Mask.Trial := ⟨u,a%(2^rank n*2)⟩
  have s : c∈batch m u.length := by
    refine List.mem_flatMap.mpr ⟨u,listed _,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)))
  have v : Valid m c := by
    refine ⟨p,fun w z => ?_⟩
    let b := Queue.launch 0 (data (tape w u))
    have g := h w z
    rw [Queue.Panel.deck,q.clock] at g
    rw [atTime,Queue.Panel.deck,q.clock]
    change q.stream (b+(beginAt n+a%(2^rank n*2))) (q.tap (rank n))=vote w
    rw [←Nat.add_assoc]
    apply Eq.trans (Queue.Mask.Trial.periodic q (rank n) (b+beginAt n) a)
    rw [Nat.add_assoc,show beginAt n+a=D from Nat.add_sub_of_le l]
    exact g
  refine ⟨u.length,?_⟩
  cases t : trial m u.length with
  | some _ => rfl
  | none => exact False.elim ((List.find?_eq_none.mp t _ s) ((checked ..).mpr v))

def plan (m : Nat) (e : 0<m) : Queue.Mask.Trial :=
  let h := Queue.Mask.search (fun i => (trial m i).isSome) 0 (terminates m e) (by omega)
  (trial m h.val).get h.property

theorem valid (m : Nat) (e : 0<m) : Valid m (plan m e) := by
  let h := Queue.Mask.search (fun i => (trial m i).isSome) 0 (terminates m e) (by omega)
  apply (checked ..).mp
  have f : trial m h.val=some (plan m e) := (Option.some_get h.property).symm
  exact List.find?_some (p:=check m) f

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
