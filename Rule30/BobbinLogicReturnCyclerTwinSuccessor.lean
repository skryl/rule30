import Rule30.BobbinLogicReturnCyclerTwinMeasure

/-! Complete finite search for one successor, for known incoming
frame, period, and two positive affine multipliers. The enumeration
uses 625 times the square of one plus the first normalized output
length. This is a candidate count. Replaying a candidate still
depends on its population sizes and the sweep period. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
set_option Elab.async false

def collect {α : Type} (n : Nat) (f : Fin n → List α) := (List.finRange n).flatMap f

theorem here {α : Type} {n : Nat} {f : Fin n → List α} {x : α}
    (i : Fin n) (h : x ∈ f i) : x ∈ collect n f := by
  refine List.mem_flatMap.mpr ⟨i,?_,h⟩
  rw [List.mem_iff_get]
  exact ⟨⟨i.val,by simp⟩,by simp⟩

theorem entries {α : Type} {n : Nat} {f : Fin n → List α} {k : Nat}
    (e : ∀i,(f i).length=k) : (collect n f).length=n*k := by
  have a (w : List (Fin n)) : (w.flatMap f).length=w.length*k := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,e i,ih,Nat.succ_mul,Nat.add_comm]
  rw [collect,a,List.length_finRange]

def menu (h : Nat) (f : Frame) (k i l j : Nat) :=
  let n := size h f 0 0+1
  let z := image h f 1 1
  let x := west h f k
  let y := east h f l
  collect n fun a => collect n fun b =>
    collect 5 fun p => collect 5 fun q => collect 5 fun r => collect 5 fun s =>
      [recover z (k+i) (l+j) a.val x b.val y p q r s]

def options (h : Nat) (f : Frame) (k i l j : Nat) :=
  (menu h f k i l j).filter fun g => decide (passage h true f (adjust g k i l j))

variable {h k i l j : Nat} {f g : Frame}

theorem menuLength (h : Nat) (f : Frame) (k i l j : Nat) :
    (menu h f k i l j).length=(size h f 0 0+1)*(size h f 0 0+1)*625 := by
  rw [Nat.mul_assoc]
  unfold menu
  dsimp only
  apply entries
  intro a
  apply entries
  intro b
  change _=5*(5*(5*(5*1)))
  apply entries
  intro p
  apply entries
  intro q
  apply entries
  intro r
  apply entries
  exact fun _ => rfl

theorem valid (e : g∈options h f k i l j) : passage h true f (adjust g k i l j) :=
  of_decide_eq_true (List.mem_filter.mp e).2

theorem listed (e : passage h true f (adjust g k i l j)) (p : 0<k) (q : 0<l) :
    normalize g ∈ options h f k i l j := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
  · obtain ⟨a,b,d,r,s,t,v⟩ := includes e p q
    rw [←v]
    exact here a (here b (here d (here r (here s (here t (List.mem_singleton.mpr rfl))))))
  · exact e.replace ⟨Calls.Ages.Fold.Same.refl _,fun _ _ => rfl⟩
      (fun _ => (equivalent g).adjust k i l j)

theorem complete (p : 0<k) (q : 0<l) :
    (∃g, passage h true f (adjust g k i l j)) ↔ options h f k i l j ≠ [] := by
  constructor
  · rintro ⟨g,e⟩ v
    have t := listed e p q
    rw [v] at t
    exact List.not_mem_nil t
  · intro t
    obtain ⟨g,u,i⟩ := List.exists_cons_of_ne_nil t
    exact ⟨g,valid (by rw [i]; exact List.mem_cons_self ..)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
