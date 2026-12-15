import Rule30.HiddenTileSpruceCone
import Rule30.HiddenTileSpruceScan

/-! The raw comparison word of the second generated head also
defines an ordinary stationary detector on every tick. -/
namespace Rule30.HiddenTile.Spruce
open Plate (tag scan sample)

def detector : Detector :=
  ⟨-1066,List.ofFn (fun i : Fin 19 => tag.testBit i.val),
    by intro k
       have h := List.length_ofFn (f:=fun i : Fin 19 => tag.testBit i.val)
       rw [k] at h
       contradiction⟩

def edit (x : Row) (d : Nat) (r : Int) (t : Nat) :=
  if t<d then run x t else run (Mast.flip (run x d) r) (t-d)

def prior (x : Row) (d : Nat) (r : Int) (t : Nat) :=
  if t≤d then run x t else run (Mast.flip (run x d) r) (t-d)

variable {x y : Row} {d j t n p : Nat} {r : Int} {v : Bool}

theorem fires : detector.fires x ↔ Strip x (-1066) 19 tag := by
  simp only [Detector.fires,detector,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact h ⟨i,by rw [List.length_ofFn];exact l⟩
  rintro h ⟨i,l⟩
  rw [List.length_ofFn] at l
  exact h i l

theorem observes (l : t<9800) (h : Strip x (-12000+↑t) (21020-2*t) p) :
    detector.fires x ↔ (p>>>(10934-t))%2^19=tag := by
  rw [fires]
  have f (i : Nat) (g : i<19) :
      x (-1066+↑i)=((p>>>(10934-t))%2^19).testBit i := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and,Nat.testBit_shiftRight,
      show (-1066:Int)+↑i= -12000+↑t+↑(10934-t+i:Nat) by omega,h _ (by omega)]
  constructor
  · intro a
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<19
    · rw [←f _ g,a _ g]
    rw [Nat.testBit_mod_two_pow,decide_eq_false g,Bool.false_and,
      Nat.testBit_lt_two_pow (x:=tag) (Nat.lt_of_lt_of_le (show tag<2^19 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro e i g
  rw [f _ g,e]

theorem later (x : Row) (d : Nat) (r : Int) (t : Nat) :
    prior x d r (t+1)=step (edit x d r t) := by
  rw [prior,edit]
  by_cases h : t<d
  · rw [if_pos h,if_pos (by omega),run]
  rw [if_neg h,if_neg (by omega),show t+1-d=t-d+1 by omega,run]

theorem current (x : Row) (d : Nat) (r : Int) (t : Nat) :
    edit x d r t=if t=d then Mast.flip (prior x d r t) r else prior x d r t := by
  rw [edit,prior]
  rcases Nat.lt_trichotomy t d with a|a|a
  · rw [if_pos a,if_neg (by omega),if_pos (by omega)]
  · rw [a,if_neg (by omega),if_pos rfl,if_pos (by omega),Nat.sub_self,run]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem update (a : r= -12000+↑d+↑j)
    (h : Strip (prior x d r t) (-12000+↑t) (21020-2*t) p) :
    Strip (edit x d r t) (-12000+↑t) (21020-2*t) (sample d j t p) := by
  rw [current,sample]
  by_cases q : t=d
  · rw [if_pos q,if_pos q]
    intro i hi
    rw [Mast.flip,h _ hi,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=j
    · rw [if_pos (by omega),e];simp
    rw [if_neg (by omega)]
    simp [e,show j≠i by omega]
  rw [if_neg q,if_neg q]
  exact h

theorem trace (a : r= -12000+↑d+↑j)
    (h : Strip (prior x d r t) (-12000+↑t) (21020-2*t) p)
    (l : t+n≤9800) (q : scan v d j n t p=true) :
    ∀u,t≤u → u<t+n → (detector.fires (edit x d r u) ↔ v=true ∧ u=6255) := by
  induction n generalizing t p with
  | zero => intro u lo hi;omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at q
    have aa := update a h
    intro u lo hi
    by_cases e : u=t
    · rw [e,observes (by omega) aa]
      exact q.1
    have next : Strip (prior x d r (t+1)) (-12000+↑(t+1)) (21020-2*(t+1))
        (tick (sample d j t p)) := by
      have f := Strip.next (x:=edit x d r t) (t:=0) (j:= -12000+↑t)
        (k:=21020-2*t) (p:=sample d j t p) (by rw [Ruler.origin];exact aa)
      intro i l
      have w := f i (by omega)
      rw [Ruler.frame,run,run,show (-12000:Int)+↑t+↑i+↑(0+1:Nat)= -12000+↑(t+1)+↑i by omega] at w
      rw [later];exact w
    exact ih next (by omega) q.2 _ (by omega) (by omega)

theorem checkedPrefix {b : Bool} (a : r= -12000+↑d+↑j)
    (q : scan v d j 9800 0 (Plate.full b)=true) (l : t<9800) :
    detector.fires (edit (load b) d r t) ↔ v=true ∧ t=6255 := by
  have h : Strip (prior (load b) d r 0) (-12000+↑(0:Nat)) (21020-2*0) (Plate.full b) := by
    rw [prior,if_pos (by omega),run]
    exact Plate.complete b
  exact trace a h (by decide) q _ (by omega) l

end Rule30.HiddenTile.Spruce
