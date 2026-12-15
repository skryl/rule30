import Rule30.SparseTagOperand

/-!
The reader first infers the input length and elapsed time, then
rolls a visible part of the physical comparison back that many ticks.
Its arguments are only the cells of one finite window.
-/
namespace Rule30.SparseTag.Shared

open Plan.Target (window)
open Preview (view)

def site (r : Nat) := r/100000-1
def enough (v : Bits) : Prop :=
  let r := v.length/2
  100000≤r ∧ ∀ i : Fin 128, view v (↑(site r)+↑i.val)=false

instance (v : Bits) : Decidable (enough v) := by unfold enough;infer_instance

theorem check (x : Row) (r : Nat) :
    enough (window x r) ↔ 100000≤r ∧ Preview.Blank x (site r) := by
  simp only [enough,Preview.extent]
  apply and_congr_right
  intro a
  constructor
  · intro h i l
    rw [←Preview.viewAgrees x r (↑(site r)+↑i) (by omega) (by unfold site;omega)]
    exact h ⟨i,l⟩
  intro h i
  rw [Preview.viewAgrees _ _ _ (by omega) (by unfold site;omega)]
  exact h _ i.isLt


theorem raysSeen (x : Row) {p r : Nat} (h : p≤r) :
    Archive.rays (view (window x r)) p (p+r+1)=Archive.rays x p (p+r+1) := by
  apply List.ext_getElem
  · rw [Preview.lengthRays,Preview.lengthRays]
  intro i l m
  rw [Preview.indexRays,Preview.indexRays]
  rw [Preview.lengthRays] at l
  unfold view
  simp only [Preview.extent]
  rw [List.getElem?_eq_getElem (by rw [window,List.length_ofFn];omega)]
  simp only [Option.getD_some,window,List.getElem_ofFn]
  congr 1
  omega

def pastCells (x : Row) (r n t : Nat) :=
  Archive.recover (Archive.rays x (edge n+t : Nat) (edge n+t+r+1)) t

theorem priorCells (w : Bits) (r t : Nat) (h : edge w.length+t≤r) :
    ∃ z, pastCells (view (window (run (code.row w) t) r)) r w.length t=
      Archive.rays (code.row w) (edge w.length) (edge w.length+t+r+1) ++ z := by
  rw [pastCells,raysSeen _ h,Archive.travel (stored w).tip]
  exact (by
    have u := Archive.rollback
      (Archive.rays (code.row w) (edge w.length) (edge w.length+t+r+1)) [] t
    rwa [List.append_nil] at u)


def extract (x : Row) (r n t : Nat) :=
  let bits := pastCells x r n t
  List.ofFn fun i : Fin n => !bits[(↑(edge n)-address n i.val).toNat]?.getD false

theorem recovered (w : Bits) (t r : Nat) (h : edge w.length+t+70000*band w.length≤r) :
    extract (view (window (run (code.row w) t) r)) r w.length t=w := by
  obtain ⟨z,e⟩ := priorCells w r t (by omega)
  apply List.ext_getElem
  · simp only [extract,List.length_ofFn]
  intro i l m
  have a := inBounds w.length i m
  have p : (↑(edge w.length)-address w.length i).toNat <
      (Archive.rays (code.row w) (edge w.length) (edge w.length+t+r+1)).length := by
    rw [Preview.lengthRays];omega
  unfold extract
  rw [List.getElem_ofFn]
  dsimp only
  rw [e]
  rw [List.getElem?_append_left p,List.getElem?_eq_getElem p,Preview.indexRays,
    show (↑(edge w.length)-(↑(edge w.length)-address w.length i).toNat:Int)=
      address w.length i by omega,exactBit (installed w) i m]
  exact Bool.not_not _


def snapshot (w : Bits) (d : Nat) := run (code.row w) (age w.length d)

def sufficient (w : Bits) (d : Nat) := 100000*(edge w.length+age w.length d+2)

theorem enoughEventually (w : Bits) (d : Nat) {r : Nat} (l : sufficient w d≤r) :
    enough (window (snapshot w d) r) := by
  rw [check]
  unfold sufficient at l
  refine ⟨by omega,fun i _ => ?_⟩
  exact ((stored w).tip.after _).2 _ (by unfold site;omega)

def retrieve (v : Bits) : Bits × Nat :=
  let x := view v
  let r := v.length/2
  let p := Archive.last x r
  let n := (Archive.get x p).length
  let t := p-edge n
  (extract x r n t,t)

theorem found {w : Bits} {d r : Nat} (p : prior w d)
    (h : enough (window (snapshot w d) r)) :
    retrieve (window (snapshot w d) r)=(w,age w.length d) := by
  obtain ⟨u,a⟩ := (check _ _).mp h
  have m := visible p a
  have g : edge w.length+age w.length d+70000*band w.length≤r := by unfold site at m;omega
  have l : edge w.length+age w.length d≤r := by omega
  have e := ((stored w).tip.after (age w.length d)).locate l
  unfold retrieve
  simp only [Preview.extent,(Preview.viewAgrees _ r).last,snapshot,e]
  rw [(Preview.viewAgrees _ _).get l,(stored w).restored,tag,List.length_replicate,
    Nat.add_sub_cancel_left,recovered w _ _ g]

end Rule30.SparseTag.Shared
