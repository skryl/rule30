import Rule30.QueueVetoGeneratedRay

/-! A power-of-two return extends 300 sites west of the tap.
Seven inverse ticks then identify the ordinary row at the actual
generated read. All uses of the short inverse are local. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

theorem echo (i : Int) (l : -268≤i) :
    frame (run (start k b) (date k)) 7 i=start k b (i-↑(date k)) := by
  have a := returns k b (i-↑(date k)) (by unfold ray;omega)
  rw [←full,frame,run_add,Int.natCast_add,
    show i-↑(date k)+(↑(date k)+↑(7:Nat))=i+↑(7:Nat) by omega] at a
  exact a

theorem patch (i : Int) (l : -268≤i) :
    start k b (i-↑(date k))=frame (plate k b) 7 i := by
  have r := (echo k true i l).symm
  rw [idle,restored] at r
  cases b with
  | true => rw [idle];exact r
  | false =>
    by_cases g : 17≤i ∧ i≤31
    · rw [start,if_pos (by refine ⟨rfl,?_⟩;unfold ray;omega),Int.sub_add_cancel]
    rw [start,if_neg (by unfold ray;omega),r]
    exact light_cone (fun j u v => (samePlate k j (by omega)).symm)

theorem atRank (i : Int) (l : -268≤i) :
    run (start k b) (date k) i=plate k b i := by
  have a : ∀ j≥(-268:Int), frame (run (start k b) (date k)) 7 j=frame (plate k b) 7 j :=
    fun j u => (echo k b j u).trans (patch k b j u)
  exact Edge.previous ((size k b).run _) ⟨_,stopped k b⟩ a i l

theorem reading : run (start k b) (date k) 31=b := by
  rw [atRank k b 31 (by decide),polarity]

theorem distinct : Rightmost (start k false) (start k true) (ray k) := by
  have m := reading k false
  have n := reading k true
  constructor
  · intro g
    have e : ∀ j≥ray k,start k false j=start k true j := by
      intro j hj
      by_cases v : j=ray k
      · rw [v,g]
      exact unchanged k j (by omega)
    have u := Ruler.same e (date k) _ (Int.le_refl _)
    rw [frame,frame,ray,Int.sub_add_cancel,m,n] at u
    exact Bool.false_ne_true u
  exact fun i l => unchanged k i (.inr l)

theorem raw (e : Nat) :
    (clock k b e).tap (rank k)+↑(date k)=31 ∧
    (clock k b e).row (date k) ((clock k b e).tap (rank k))=b := by
  rw [tap,Clock.row,show (clock k b e).P=1 from rfl,Nat.one_mul,frame,ray,Int.sub_add_cancel]
  exact ⟨rfl,reading k b⟩

end Rule30.QueueVeto.Generated
