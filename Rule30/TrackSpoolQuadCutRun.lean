import Rule30.TrackSpoolQuadCutOrbit
import Rule30.TrackSpoolSwitchCut

/-! Two independent interventions on a common unedited orbit.
Delete the actual high of a generated singleton Y script at
either of two successive generations. The following observed X
phase is reversed. The edited runs are diagnostic and do not
claim valid post-edit tapes. -/
namespace Rule30.TrackSpool.Quad.Cut
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (data full select phase)
set_option Elab.async false
set_option maxHeartbeats 1900000

def passNo (h : Nat) (v : Bool) := 2*h+5+2*v.toNat
def ray (z : Int) (v : Bool) (r j : Nat) := z-↑(8+point v r j:Nat)
def clockRay (z : Int) (v : Bool) (r h t : Nat) :=
  z-↑(8+(pitch r*lanes h t+target v):Nat)
def pin (y : Row) (s : Nat) (z : Int) (v : Bool) (r j : Nat) :=
  let a := along (z-8) r j
  if v then History.route y s a false false 2 true
  else History.literal y s a false 2 true
def phaseAt (P : Word) (h t : Nat) (w : Word) (v : Bool) :=
  cursor (sweep P (phase t) (initial (phase t)) (select h t w)) v
def Enabled (P : Word) (h t : Nat) (w : Word) (v : Bool) (j : Nat) :=
  (select h t w)[j]?=some false ∧
    (v=true → (sweep P (phase t) (initial (phase t)) ((select h t w).take j)).lo=false)

variable {x : Row} {P w : Word} {s h t j i r m : Nat} {z : Int} {q : Q} {p b v : Bool}

theorem room (P : Word) (v : Bool) : panelNo v<radius P := by
  have a : 12≤8*P.length+12 := by omega
  have l : 1≤P.length+1 := by omega
  have c : 12≤Switch.capacity P := by
    simpa [Switch.capacity] using Nat.mul_le_mul a (Nat.mul_le_mul l l)
  have := sized P
  unfold radius panelNo;split <;> omega

theorem place (g : Live x s z q (ribbon P p r m w)) (l : j<m) (d : w[j]?=some b) :
    Live x s (along z r j) (sweep P p q (w.take j)) (layer P p r (m-j) b) := by
  induction w generalizing z q m j with
  | nil => contradiction
  | cons c w ih =>
    cases j
    · have f : c=b := by simpa using d
      subst c
      rw [along,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,List.take_zero,sweep,Nat.sub_zero]
      exact firstLayer g
    rename_i j
    have u := ih (pass g) (j:=j) (by omega) d
    rw [update,if_neg (by omega),show m-1-j=m-(j+1) by omega] at u
    rw [down,List.take_succ_cons,sweep]
    exact u

theorem facts (k : Enabled P h t w v j) :
    j<Switch.count t ∧ (data h t w)[j]?=some false ∧
    Marked v P (phase t) (initial (phase t)) (data h t w) j := by
  have a := (List.getElem?_eq_some_iff.mp k.1).choose
  have l : j<Switch.count t := by simpa [select] using a
  have h₀ : (data h t w)[j]?=some false := by
    rw [data,List.getElem?_append_left a,k.1]
  exact ⟨l,h₀,fun u => ⟨by rw [data,List.take_append_of_le_length (Nat.le_of_lt a)];exact k.2 u,h₀⟩⟩

theorem written (g : Installed x (date i) z P (radius P) h t w) (k : Enabled P h t w v j) :
    pin (run x (age v i)) (date i) z v (radius P) j=true := by
  obtain ⟨l,d,e⟩ := facts k
  have u := place g l d
  cases v
  · exact History.initialPins u (i:=2) (room P false) false true
  have y := History.selected u false false (i:=2) (room P true) (by simp) true
  rw [(e rfl).1] at y
  exact y

theorem sameRay (x : Row) (z : Int) (v : Bool) (r j i : Nat) :
    pin x (date i) z v r j=x (ray z v r j+↑(age v i)) := by
  cases v <;> simp [pin,History.route,History.literal,History.edge,History.sourceAt,
    History.index,age,ray,point,localPos,offset,panelNo,pairAt,unitAt,along] <;>
    congr 1 <;> omega

theorem times (P : Word) (h t : Nat) (v : Bool) :
    let i := passNo h v
    let e := exponent P h t i
    History.time P h t i=age v e ∧
    History.time P h t (i+1)=age v e+wait v e ∧
    (v=false → stamp P h t (i+1)+1=History.time P h t (i+1)) ∧
    (v=true → stamp P h t (i+1)=History.time P h t (i+1)) := by
  intro i e
  have h₀ : stamp P h t (i+1)=date (e+1) := by
    rw [stamp,show exponent P h t (i+1)=e+1 by unfold e exponent;omega]
  have h₁ : date (e+1)=date e+30*2^e := by
    have := Nat.two_pow_pos e
    unfold date Cross.time;rw [Nat.pow_succ];omega
  have h₂ := elapsed v e
  simp only [History.time,h₀,h₁,show stamp P h t i=date e from rfl,age]
  unfold depth at h₂
  cases v <;> simp only [show i=passNo h _ from rfl,passNo,Bool.toNat_true,Bool.toNat_false,
    Bool.false_eq_true,↓reduceIte] at h₂ ⊢ <;> repeat' first | split | omega
  all_goals simp <;> omega

theorem viewed (P : Word) (x : Row) (z : Int) (h t : Nat) (v : Bool) :
    let i := passNo h v+1
    (History.display P x z h t i).phase=
      Weave.slot (x (clockRay z v (radius P) h t+↑(History.time P h t i))) := by
  intro i
  obtain ⟨_,_,a,b⟩ := times P h t v
  cases v
  · have g : i/2=h+3 := by unfold i passNo;simp;omega
    have k : History.time P h t i=stamp P h t i+1 := (a rfl).symm
    simp only [History.display,g,if_neg (show ¬h+3≤h+2 by omega),↓reduceIte,
      History.midRead,History.flag,k]
    unfold clockRay target along
    congr 2 <;> simp <;> omega
  have g : i/2=h+4 := by unfold i passNo;simp;omega
  have k : History.time P h t i=stamp P h t i := (b rfl).symm
  simp only [History.display,g,if_neg (show ¬h+4≤h+2 by omega),
    if_neg (show h+4≠h+3 by omega),reused,footer,k]
  unfold clockRay target along
  congr 2 <;> simp <;> omega

theorem changed (z : Int) (k : Enabled P h t w v j) (l : span (radius P) h t≤i) :
    let x := board P z (radius P) h t w
    let y := edit x (age v i) z (8+point v (radius P) j)
    run y (wait v i) (clockRay z v (radius P) h t+↑(age v i+wait v i:Nat))=
      (!phaseAt P h t w v) := by
  intro x y
  obtain ⟨f,a,d⟩ := facts k
  have u := read (room P v) f (List.getElem?_eq_some_iff.mp a).choose d
  have r := repeatAt (exterior P z (radius P) h t w) (fit _ _ _ _ _ _)
    (by rwa [width] : (word P (radius P) h t w).length≤i)
    (j:=8+(pitch (radius P)*lanes h t+target v)) (by rw [width,span];unfold target;split <;> omega)
    v (8+point v (radius P) j)
  have s : (data h t w).take (Switch.count t)=select h t w := by
    have e : (select h t w).length=Switch.count t := List.length_ofFn
    rw [data,←e,List.take_left]
  simp only [size,result,s] at u
  exact Option.some.inj (r.symm.trans u)

theorem ordinary (z : Int) (P w : Word) (h t : Nat) (v : Bool) :
    let i := passNo h v+1
    let x := board P z (radius P) h t w
    (History.display P (run x (History.time P h t i)) z h t i).phase=
      Weave.slot (phaseAt P h t w v) := by
  have r : ∀k, Installed (board P z (radius P) h t w) (stamp P h t k) z P (radius P) h t w :=
    fun k => live _ _ _ (by unfold exponent;omega)
  have s : (data h t w).take (Switch.count t)=select h t w := by
    have e : (select h t w).length=Switch.count t := List.length_ofFn
    rw [data,←e,List.take_left]
  cases v
  · intro i x
    have g : i/2=h+3 := by unfold i passNo;simp;omega
    have d : History.time P h t i=stamp P h t i+1 := ((times P h t false).2.2.1 rfl).symm
    have u := History.finish (r i)
    rw [size,s] at u
    simp only [History.display,g,if_neg (show ¬h+3≤h+2 by omega),↓reduceIte,
      History.midRead,d,x,u];rfl
  intro i x
  have g : i/2=h+4 := by unfold i passNo;simp;omega
  have d : History.time P h t i=stamp P h t i := ((times P h t true).2.2.2 rfl).symm
  have u := returnBit (r i) true
  rw [size,s] at u
  simp only [History.display,g,if_neg (show ¬h+4≤h+2 by omega),
    if_neg (show h+4≠h+3 by omega),reused,d,x,u];rfl

theorem intervention (z : Int) (k : Enabled P h t w v j) :
    let i := passNo h v
    let e := exponent P h t i
    let a := History.time P h t i
    let b := History.time P h t (i+1)
    let x := board P z (radius P) h t w
    let y := edit x a z (8+point v (radius P) j)
    let c := phaseAt P h t w v
    pin (run x a) (date e) z v (radius P) j=true ∧
    y (ray z v (radius P) j+↑a)=false ∧
    (History.display P (run x b) z h t (i+1)).phase=Weave.slot c ∧
    (History.display P (run y (b-a)) z h t (i+1)).phase=Weave.slot (!c) := by
  intro i e a b x y c
  have l : span (radius P) h t≤e := by unfold e exponent;omega
  obtain ⟨t₀,t₁,_,_⟩ := times P h t v
  have tm : a=age v e := t₀
  have u : b=age v e+wait v e := t₁
  have d := written (live P z w l) k
  refine ⟨by rw [tm];exact d,?_,ordinary _ _ _ _ _ _,?_⟩
  · rw [sameRay] at d
    unfold y edit Window.setAt ray
    rw [if_pos rfl,Cross.raw,tm]
    exact congrArg Bool.not d
  change (History.display _ _ _ _ _ (passNo h v+1)).phase=_
  rw [viewed]
  change Weave.slot (run y (b-a) (clockRay z v (radius P) h t+↑b))=_
  unfold y
  rw [tm,u,Nat.add_sub_cancel_left]
  exact congrArg Weave.slot (changed z k l)

end Rule30.TrackSpool.Quad.Cut
