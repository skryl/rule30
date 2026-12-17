import Rule30.DoubleRelayBobbinTrackTwinSource

/-! Every finite prefix has a divergent extension for the actual eight
appendants. The extension is a Queue word. It need not be in the image
of the compiler from two-counter programs. -/
namespace Rule30.TrackQuorum.Dense
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def Style (p : CTS.Program) :=
  p.size=8 ∧ ∀i : Fin p.size,(p.rules i).length%4=0 ∧
    (i.val%4<2 → ∃j : Nat,2≤j ∧ j≤3 ∧ (p.rules i)[j]?=some true)

theorem style {P : Word} (a : P≠[]) : Style (Track.Shape.table P) := by
  refine ⟨rfl,fun ⟨i,hi⟩ => ?_⟩
  have e : (Track.Shape.appendants P)[i]?=some ((Track.Shape.table P).rules ⟨i,hi⟩) := by
    rw [Track.Shape.appendants,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact hi),
      List.getElem_ofFn]
  rw [Track.Shape.fixed] at e
  generalize (Track.Shape.table P).rules ⟨i,hi⟩=w at e ⊢
  change w.length%4=0 ∧ (i%4<2 → ∃j : Nat,2≤j ∧ j≤3 ∧ w[j]?=some true)
  change i<8 at hi
  have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at e <;>
    subst w
  · exact ⟨rfl,fun _ => ⟨2,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,fun _ => ⟨3,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,fun h => False.elim ((by decide : ¬2<2) h)⟩
  · exact ⟨rfl,fun h => False.elim ((by decide : ¬3<2) h)⟩
  · exact ⟨rfl,fun _ => ⟨2,by decide,by decide,rfl⟩⟩
  · refine ⟨by rw [Track.Shape.long_length];omega,fun _ => ?_⟩
    cases P with
    | nil => contradiction
    | cons b P =>
      cases b
      · exact ⟨2,by decide,by decide,rfl⟩
      · exact ⟨3,by decide,by decide,rfl⟩
  · exact ⟨rfl,fun h => False.elim ((by decide : ¬2<2) h)⟩
  · exact ⟨rfl,fun h => False.elim ((by decide : ¬3<2) h)⟩

variable {p : CTS.Program} {x : CTS.Config p}

def Seed (x : CTS.Config p) :=
  (x.phase.val+x.tape.length)%4=2 ∧
  ∃j : Nat,(x.phase.val+j)%4<2 ∧ x.tape[j]?=some true

theorem step (h : Style p) (a : Seed x) : Seed (CTS.next x) := by
  obtain ⟨i,w⟩ := x
  obtain ⟨e,j,l,b⟩ := a
  change (i.val+w.length)%4=2 at e
  change (i.val+j)%4<2 at l
  change w[j]?=some true at b
  match w with
  | [] => simp at b
  | y::u =>
    rw [List.length_cons] at e
    obtain ⟨d,good⟩ := h.2 i
    let r := if y then p.rules i else []
    have mod4 : r.length%4=0 := by unfold r;cases y <;> first | exact d | rfl
    have out : (if y then u++p.rules i else u)=u++r := by
      unfold r;cases y <;> simp
    change (((i.val+1)%p.size)+(if y then u++p.rules i else u).length)%4=2 ∧
      ∃k,(((i.val+1)%p.size)+k)%4<2 ∧ (if y then u++p.rules i else u)[k]?=some true
    rw [out,List.length_append,show (i.val+1)%p.size=(i.val+1)%8 by exact congrArg ((i.val+1)%·) h.1]
    refine ⟨by omega,?_⟩
    match j with
    | 0 =>
      obtain rfl := Option.some.inj (show some y=some true from b)
      obtain ⟨k,m,n,v⟩ := good (by omega)
      refine ⟨u.length+k,by omega,?_⟩
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      exact v
    | j+1 =>
      have u₁ : u[j]?=some true := b
      refine ⟨j,by omega,?_⟩
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp u₁
      rw [List.getElem?_append_left lt]
      exact u₁

theorem never (h : Style p) (a : Seed x) : ¬Halts CTS.next CTS.halted x := by
  have v (t : Nat) : Seed (iterateSource CTS.next x t) := by
    induction t generalizing x with
    | zero => exact a
    | succ t ih => exact ih (step h a)
  rintro ⟨k,f⟩
  obtain ⟨_,j,_,u⟩ := v k
  rw [show (iterateSource CTS.next x k).tape=[] from f] at u
  simp at u

def gap (w : Word) := (4-w.length%4)%4
def tail (w : Word) := List.replicate (gap w) false ++ [true,false]

theorem short (w : Word) : (tail w).length≤5 := by
  rw [tail,List.length_append,List.length_replicate,show [true,false].length=2 from rfl]
  unfold gap;omega

theorem dense (h : Style p) (w : Word) :
    ¬Halts CTS.next CTS.halted (CTS.initial p (w++tail w)) := by
  apply never h
  simp only [Seed,CTS.initial,tail,List.length_append,List.length_replicate,
    show [true,false].length=2 from rfl,Nat.zero_add]
  refine ⟨by unfold gap;omega,w.length+gap w,by unfold gap;omega,?_⟩
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate,
    Nat.sub_self]
  rfl

theorem fixed : Style Track.Fixed.source := style Track.Fixed.nonempty
theorem twin : Style Track.Twin.Fixed.program := style Track.Twin.Fixed.nonempty

end Rule30.TrackQuorum.Dense
