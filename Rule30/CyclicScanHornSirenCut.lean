import Rule30.CyclicScanHornSirenGeneration
import Rule30.HiddenTileHollyNineSevenEdit

/-! A single-site diagnostic at any generating high. Setting the active-low head at +7 to one diverts that generation and every later write onto the live ordinary path. Both detector laws include windows straddling the edit. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

def drop (s : Plan) (k : Nat) : Plan := fun j => s (k+j)

theorem shifted (s : Plan) (k : Nat) :
    Seven.shifted (script s) (7*k)=script (drop s k) := by
  funext i
  rw [Seven.shifted,script,script,show (7*k+i)/7=k+i/7 by omega,
    show (7*k+i)%7=i%7 by omega,drop,Nat.add_assoc,drop]

variable {x y : Row} {s : Plan} {b : Bool} {k : Nat}

theorem Ready.drop (g : Ready x s b) (k : Nat) :
    Ready (run x (readTime k)) (HornSiren.drop s k) b := by
  have h := Seven.rebased (g.here k)
  rw [shifted] at h
  exact h

def cancel (x : Row) : Row := fun j => if j=7 then true else x j
def cut (x : Row) (k : Nat) := cancel (run x (readTime k))
def changed (x : Row) (k t : Nat) :=
  if t<readTime k then run x t else run (cut x k) (t-readTime k)

theorem Ready.single (g : Ready x s true) (h : s k=badge) :
    run x (readTime k) 7=false ∧ cut x k 7=true ∧
    (∀j,j≠7 → cut x k j=run x (readTime k) j) ∧
    Ready (cut x k) (HornSiren.drop s k) false := by
  have a := g.drop k
  rw [Ready,begins,HornSiren.drop,Nat.add_zero,h] at a
  refine ⟨by rw [g.head,h];rfl,by rw [cut,cancel,if_pos rfl],
    fun j l => by rw [cut,cancel,if_neg l],?_⟩
  rw [Ready,begins,show HornSiren.drop s k 0=badge from h]
  constructor
  · intro j l
    rw [cut,cancel,if_neg (by omega)]
    exact a.base j l
  intro j l
  change j<8 at l
  have q : ∀r : Fin 8,(data 0).testBit r.val=
      if (0:Int)+↑r.val=7 then true else (data 3).testBit r.val := by decide
  change (data 0).testBit j=_
  rw [cut,cancel,q ⟨j,l⟩]
  exact congrArg (fun v => if (0:Int)+↑j=7 then true else v)
    (a.word j (by change j<10;omega))

theorem Ready.cutRead (g : Ready x s true) (h : s k=badge) (i : Nat) (l : k≤i) :
    changed x k (readTime i) 7=(!on (s i) false) ∧
    payload (changed x k (writeTime i))=send (s i) false ∧
    pins (changed x k (writeTime i))≠flag := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := (g.single h).2.2.2
  have c := a.head j
  have d := a.writes j
  rw [changed,if_neg (by unfold readTime period;omega),changed,
    if_neg (by unfold writeTime readTime period;omega),
    show readTime (k+j)-readTime k=readTime j by unfold readTime period;omega,
    show writeTime (k+j)-readTime k=writeTime j by unfold writeTime readTime period;omega]
  exact ⟨c,d.1,fun e => Bool.false_ne_true ((flagged _ _).mp (d.2.2.1.mp e)).2⟩

theorem short (g : Ready x s true) (f : Ready y s false) (t : Nat) (l : t<4096) :
    run x t sensor=run y t sensor := by
  apply Aligned.trace g f
  intro i e
  have q : i=0 := by unfold period at e;omega
  subst i
  have u : cost (script s 0).pre<5 := by
    rw [script,show 0%7=0 by decide,command]
    decide
  exact iff_of_false (fun h => (Nat.ne_of_lt u) h.1) (fun h => (Nat.ne_of_lt u) h.1)

def vertical (x : Row) (k t : Nat) := ∀d,d<4096 → changed x k (t+d) sensor=beat 0 d

theorem Ready.afterCut (g : Ready x s true) (h : s k=badge) (t : Nat) :
    (vertical x k t ↔ t<readTime k ∧ Signal s true t) ∧
    (detector.fires (changed x k t) ↔ t<readTime k ∧ Signal s true t) := by
  have a := (g.single h).2.2.2
  by_cases u : t<readTime k
  · have e : vertical x k t ↔ found x t := by
      unfold vertical found
      apply forall_congr'
      intro d
      apply forall_congr'
      intro l
      rw [changed]
      split
      · rfl
      rw [←short (g.drop k) a _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]
    rw [e,changed,if_pos u,and_iff_right u]
    exact g.alarm t
  have e : vertical x k t ↔ found (cut x k) (t-readTime k) := by
    unfold vertical found
    apply forall_congr'
    intro d
    rw [changed,if_neg (by omega),show t+d-readTime k=t-readTime k+d by omega]
  rw [e,changed,if_neg u,iff_false_intro u,false_and,iff_false,iff_false,and_comm]
  exact a.quiet _

end Rule30.CyclicScan.HornSiren
