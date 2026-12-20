import Rule30.TrackSpoolQuadPins

/-! Literal inputs occupy independent lanes. The first m
selected literals are followed by the rest of the word with
high placeholders. All reserve lanes preserve the scan. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open Switch (phase full data select address)
set_option Elab.async false
set_option maxHeartbeats 1200000

def lanes (h t : Nat) := Switch.count t+full h t
def span (r h t : Nat) := 8+(pitch r*lanes h t+41)
def word (P : Word) (r h t : Nat) (w : Word) :=
  lead (phase t) ++ ribbon P (phase t) r (Switch.count t) (data h t w)
def board (P : Word) (z : Int) (r h t : Nat) (w : Word) : Row := fun i =>
  if i≤z then (word P r h t w)[(z-i).toNat]?.getD (Pulse.base z i)
  else Pulse.base z i
def date (e : Nat) := Cross.time e+6
def Installed (x : Row) (s : Nat) (z : Int) (P : Word) (r h t : Nat) (w : Word) :=
  Live x s (z-8) (initial (phase t)) (ribbon P (phase t) r (Switch.count t) (data h t w))
def position (z : Int) (r h t i : Nat) := ray (along (z-8) r (address h t i)) r

variable {x : Row} {z : Int} {P w : Word} {h t r i j e s m : Nat}
  {p b : Bool} {q : Q}

theorem size (h t : Nat) (w : Word) : (data h t w).length=lanes h t := by
  simp [data,select,Switch.reserve,lanes]

theorem width (P : Word) (r h t : Nat) (w : Word) :
    (word P r h t w).length=span r h t := by
  rw [word,List.length_append,(start _).1,extent,size];rfl

theorem exterior (P : Word) (z : Int) (r h t : Nat) (w : Word) :
    Front.East (board P z r h t w) z := by
  intro i l
  rw [board,if_neg (by omega)]

theorem west (P w : Word) {i : Int} (a : i≤z-↑(span r h t)) :
    board P z r h t w i=Pulse.base z i := by
  rw [board,if_pos (by omega),List.getElem?_eq_none (by rw [width];omega)];rfl

theorem fit (P : Word) (z : Int) (r h t : Nat) (w : Word) :
    Cross.view (board P z r h t w) 0 z (word P r h t w).length=word P r h t w := by
  apply Cross.see
  intro j l
  rw [Cross.raw,run,Int.natCast_zero,Int.add_zero,board,if_pos (by omega),
    show (z-(z-↑j)).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem ready (u : Front.East x z)
    (f : Cross.view x 0 z (word P r h t w).length=word P r h t w)
    (l : span r h t≤e) : Installed x (date e) z P r h t w := by
  have hh : Cross.border x (date e) z 6=east :=
    congrArg (List.take 6) (Cross.lead x z u e)
  have g : Cross.view x (date e+6) z (word P r h t w).length=word P r h t w := by
    rw [date,show Cross.time e+6+6=Cross.time e+12 by omega,
      Cross.recalled u (by rwa [width]),f]
  rw [word,List.length_append,Cross.collect] at g
  obtain ⟨a,b⟩ := List.append_inj g (Cross.length _ _ _ _)
  have d := Cross.block x (date e) z 6 (lead (phase t)).length
  rw [hh,a] at d
  have c := (congrArg Prod.fst d).symm.trans (start _).2
  rw [(start _).1] at b c
  exact ⟨c,b⟩

theorem live (P : Word) (z : Int) (w : Word) (l : span r h t≤e) :
    Installed (board P z r h t w) (date e) z P r h t w :=
  ready (exterior _ _ _ _ _ _) (fit _ _ _ _ _ _) l

theorem element (g : Live x s z q (ribbon P p r m w)) (a : w[j]?=some b) :
    ∃q' m',Live x s (along z r j) q' (layer P p r m' b) := by
  induction w generalizing j m q z with
  | nil => contradiction
  | cons c w ih =>
    cases j
    · have e : c=b := by simpa using a
      subst c
      rw [along,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      exact ⟨_,_,firstLayer g⟩
    rw [down]
    exact ih (pass g) a

theorem site (P : Word) (z : Int) (r : Nat) (w : Word) (a : i<full h t) :
    board P z r h t w (position z r h t i)=Switch.input w i := by
  let x := board P z r h t w
  let d := span r h t
  have g : Installed x (date d) z P r h t w := live P z w (Nat.le_refl _)
  obtain ⟨q,m,v⟩ := element g (Switch.literal w a)
  have f := (active v).2
  have h₀ := Cross.look x (date d+6) (unitAt (along (z-8) r (address h t i)) r)
    (token (Switch.input w i)).length 21 (by rw [tokenWidth];decide)
  rw [f,(edge q _).2,Cross.raw,date,show Cross.time d+6+6=Cross.time d+12 by omega,
    Cross.later] at h₀
  let j := address h t i
  have kj : j<lanes h t := by
    have e := List.getElem?_eq_some_iff.mp (Switch.literal w a)
    rw [←size h t w];exact e.choose
  have k : pitch r*(j+1)≤pitch r*lanes h t := Nat.mul_le_mul_left _ kj
  rw [Nat.mul_succ] at k
  have u : z-↑d<position z r h t i := by
    unfold d span position ray unitAt along
    unfold j pitch at k
    unfold pitch;omega
  have y := Front.returns (exterior P z r h t w) d (z-position z r h t i) (by omega)
  rw [show z+↑(30*2^d:Nat)-(z-position z r h t i)=position z r h t i+↑(30*2^d:Nat) by omega,
    show z-(z-position z r h t i)=position z r h t i by omega] at y
  exact y.symm.trans (Option.some.inj h₀.symm)

end Rule30.TrackSpool.Quad
