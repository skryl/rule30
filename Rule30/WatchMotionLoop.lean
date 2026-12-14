import Rule30.WatchMotionReturn

/-!
A finite motion program with positive left displacement can be
closed onto its own continuation. One legal return gives fixed
periodic tails independent of the right word.
-/
namespace Rule30.Watched.Control.Motion.Loop

open Store FeedRail
open Fifteen.Relay.Cycle (Same)

variable {p q : Rail} {n : Nat} {cs : Program} {x : Nat}

theorem extend (h : Same p q n) (m : Program) :
    Same (compile m p) (compile m q) (width m+n) := by
  induction m with
  | nil => rw [width,Nat.zero_add];exact h
  | cons c m ih =>
    rw [width,Nat.add_assoc,compile,compile]
    cases c with
    | pulse b =>
      rw [Op.width,Nat.zero_add]
      exact ih.push _
    | push k z =>
      intro i hi
      rw [Op.rail,Op.rail,FeedRail.insert,FeedRail.insert]
      split
      · rfl
      rw [Op.width] at hi
      exact ih _ (by omega)

def stacked (m : Program) : Nat → Rail
  | 0 => fun _ => false
  | k+1 => compile m (stacked m k)

def loop (m : Program) : Rail := fun i => stacked m (i+1) i

theorem force (pos : 0<width cs) (n l : Nat) (le : n≤l) :
    Same (stacked cs n) (stacked cs l) n := by
  induction n generalizing l with
  | zero => intro i h;omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ : ∃ j,l=j+1 := ⟨l-1,by omega⟩
    have a := extend (ih l (by omega)) cs
    intro i hi
    exact a i (by omega)

theorem early (pos : 0<width cs) (n : Nat) : Same (stacked cs n) (loop cs) n := by
  intro i hi
  exact (force pos (i+1) n hi i (by omega)).symm

theorem close (pos : 0<width cs) : compile cs (loop cs)=loop cs := by
  funext i
  exact (extend (early pos i) cs i (by omega)).symm

def source (m : Program) (x : Nat) := build (loop m) x

theorem restore (pos : 0<width cs) (h : legal cs x=true) :
    shift (width cs) (run (source cs x) (time cs))=source cs (result cs x) := by
  have a := journey h (loop cs)
  rw [start,close pos,moved] at a
  exact a

open Diagonal.Packets.Spatial

def margin (m : Program) := time m+width m

theorem returns (pos : 0<width cs) (h : legal cs x=true) (i : Int) (le : i≤ -↑(margin cs)) :
    Diagonal.Packets.Ground.right (source cs x) (time cs) i=
    Diagonal.Packets.Ground.right (source cs x) 0 (i+↑(margin cs)) := by
  have g := congrFun (restore pos h) (i+↑(margin cs))
  rw [shift,show i+↑(margin cs)-↑(width cs)=i+↑(time cs) by unfold margin;omega] at g
  rw [Diagonal.Packets.Ground.right,g,Diagonal.Packets.Ground.right,run,
    Int.natCast_zero,Int.add_zero,source,source,build,build,if_pos (by omega),if_pos (by omega)]

theorem tails (pos : 0<width cs) (le : width cs≤time cs) (h : legal cs x=true) :
    ∃ a p : Nat, 0<p ∧ a+p≤margin cs+2^(2*time cs) ∧
    ∀ j≥a,loop cs (j+p)=loop cs j := by
  have d := determines (s:=0) (d:=margin cs) (t:=time cs)
    (by unfold margin;omega) (by unfold margin;omega) (returns pos h)
  obtain ⟨a,p,u,v,f⟩ := d.repeats
  refine ⟨margin cs+a,p,u,by omega,?_⟩
  intro j hj
  have k := f (-↑j) (by omega)
  rw [show -↑j-↑p = -↑(j+p) by omega,source,Control.left,Control.left] at k
  exact k

def background (m : Program) (a p : Nat) (pos : 0<p) : Period :=
  ⟨List.ofFn fun i : Fin p => loop m (a+i.val), by rw [List.length_ofFn];omega⟩

def code (m : Program) (a p : Nat) (pos : 0<p) (x : Code Nat) : Encoding where
  left := background m a p pos
  right := ⟨[false],by decide⟩
  start _ := 1-↑a
  data w := List.ofFn fun i : Fin (a+(x w).log2+1) => source m (x w) (1-↑a+↑i.val)

theorem read {a p : Nat} {pos : 0<p} (period : ∀ j≥a,loop cs (j+p)=loop cs j) (i : Nat) :
    (background cs a p pos).read i=loop cs (a+i) := by
  simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h]
    have e : i%p=(i-p)%p := Nat.mod_eq_sub_mod (by omega)
    rw [e,ih (i-p) (by omega),←period (a+(i-p)) (by omega),show a+(i-p)+p=a+i by omega]

theorem fixed (pos : 0<width cs) (le : width cs≤time cs) (h : legal cs x=true) :
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤margin cs+2^(2*time cs) ∧
      ∀ (x : Code Nat) (w : List Bool), (code cs a p gt x).row w=source cs (x w) := by
  obtain ⟨a,p,u,l,e⟩ := tails pos le h
  refine ⟨a,p,u,l,?_⟩
  intro x w
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases lt : i<1-↑a
  · rw [if_pos lt,read e,source,build,if_pos (by omega),
      show a+(1-↑a-i-1).toNat=(-i).toNat by omega]
  rw [if_neg lt]
  simp only [List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show 1-↑a+↑(i-(1-↑a)).toNat=i by omega]
  rename_i b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [source,Control.right,short _ _ (by omega)]
  simp [Period.read]

end Rule30.Watched.Control.Motion.Loop
