import Rule30.DoubleRelayBobbinTrackStrideWindow

/-! The phase-two triple occurs only thirty commands before the first empty. This gives a unique successful appointment when the payload has length at least two. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Stride
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones mass)
set_option Elab.async false
variable {P w : Word} {s : State} {j k n : Nat}

private theorem phase (z : CTS.Config (Shape.table P)) (j : Nat)
    (g : High z j) :
    (iterateSource CTS.next z j).phase.val=(z.phase.val+j)%8 := by
  induction j generalizing z with
  | zero => exact (Nat.mod_eq_of_lt z.phase.isLt).symm
  | succ j ih =>
    have h := ih (CTS.next z) g
    rw [iterateSource,h]
    cases e : z.tape with
    | nil =>
      rw [High,Timing.sticky e] at g
      cases g
    | cons b u =>
      rw [CTS.next,e]
      change ((z.phase.val+1)%8+j)%8=_
      rw [Nat.mod_add_mod]
      congr 1
      omega

private theorem closingAt {x : CTS.Config (Shape.table P)} {t : State}
    (a : Triple.Aligned 2 x.tape) (e : iterateSource CTS.next x x.tape.length =
      Weave.start (machine P).compile t) (d : j<x.tape.length)
    (u : Triple x j) (f : (iterateSource CTS.next x j).phase.val=2) :
    iterateSource CTS.next x (j+10) = closing P := by
  have b := Triple.cross a u.1 u.2.1 d
  have short : (Weave.start (machine P).compile t).tape.length<16 :=
    Nat.lt_of_not_ge (fun s => Triple.split a (Triple.first _) e s d u)
  change (Weave.input t.2).length<16 at short
  rw [Weave.length] at short
  have g := phase x j u.1
  have h := phase x (j+10) u.2.1
  have v : (iterateSource CTS.next x (j+10)).phase.val=4 := by omega
  have w := u.2.1
  rw [High,show j+10=x.tape.length+(j+10-x.tape.length) by omega,Code.plus,e] at w
  rw [show j+10=x.tape.length+(j+10-x.tape.length) by omega,Code.plus,e] at v ⊢
  obtain ⟨p,l⟩ := t
  change 8*l.length<16 at short
  cases l with
  | nil => rw [Timing.sticky (show (Weave.start (machine P).compile (p,[])).tape=[] by rfl)] at w;cases w
  | cons y l =>
    have a' := phase (P:=P) (Weave.start (machine P).compile (p,y::l)) (j+10-x.tape.length) w
    change _=((Weave.slot p).val+(j+10-x.tape.length))%8 at a'
    rw [v] at a'
    have z : l=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at short;omega)
    subst l
    have small : j+10-x.tape.length≤1 := by
      have w' := w
      have d' : j+10-x.tape.length<(Weave.start (machine P).compile (p,[y])).tape.length := by
        change j+10-x.tape.length < (Weave.input [y]).length
        rw [Weave.length,List.length_cons,List.length_nil];omega
      rw [(Timing.cut _ _ d').2] at w'
      have correct : ∀a (i : Fin 8),(Weave.input [a])[i.val]?=some true → i.val≤1 := by decide
      exact correct y ⟨_,by omega⟩ w'
    have pn : p=true ∧ j+10-x.tape.length=0 := by cases p <;> simp [Weave.slot] at a' ⊢ <;> omega
    obtain ⟨rfl,q⟩ := pn
    rw [q] at w ⊢
    cases y
    · rfl
    cases w

theorem closes (u : Triple (Weave.start (machine P).compile s) j)
    (f : (iterateSource CTS.next (Weave.start (machine P).compile s) j).phase.val=2) :
    iterateSource CTS.next (Weave.start (machine P).compile s) (j+10) = closing P := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    let c := (machine P).compile
    let y := Weave.pivot c s.1 (Weave.stream c s)
    have a : 0<s.2.length := by
      by_cases e : s.2=[]
      · have g := u.1
        have t : (Weave.start c s).tape=[] := (Weave.empty _).mpr e
        rw [High,Timing.sticky t] at g
        cases g
      exact List.length_pos_iff.mpr e
    by_cases d : j<8*s.2.length
    · exact False.elim (Timing.first_low_mod c s j d (by rw [f]) u.1)
    have v : Triple y (j-8*s.2.length) := Triple.later (Weave.middleAt c s) (by omega) u
    have e : iterateSource CTS.next y y.tape.length =
        Weave.start c ((machine P).turn s) := by
      rw [Code.cycle]
      change Code.pass (Weave.pivot _ _ _) = _
      rw [Weave.second]
      exact congrArg (Weave.start c) ((machine P).exactly s)
    have m := Weave.middleAt c s
    rw [show j=8*s.2.length+(j-8*s.2.length) by omega,Code.plus,m] at f
    rw [show j+10=8*s.2.length+(j-8*s.2.length+10) by omega,Code.plus,m]
    by_cases z : j-8*s.2.length<y.tape.length
    · exact closingAt (Triple.second (Weave.stream c s)) e z v f
    change (iterateSource CTS.next y (j-8*s.2.length)).phase.val=2 at f
    change iterateSource CTS.next y (j-8*s.2.length+10)=_
    rw [show j-8*s.2.length=y.tape.length+(j-8*s.2.length-y.tape.length) by omega,Code.plus,e] at f
    rw [show j-8*s.2.length+10=y.tape.length+(j-8*s.2.length-y.tape.length+10) by omega,Code.plus,e]
    exact ih _ (by omega) (Triple.later e (by omega) v) f

theorem exactDate (h : 0<P.length) (u : Triple (boundary P w) j) (z : j%8=2) :
    Ends (boundary P w) (j+30) := by
  have f := phase (P:=P) (boundary P w) j u.1
  rw [show (boundary P w).phase.val=0 from rfl,Nat.zero_add,z] at f
  have g := closes (s:=(false,w)) u f
  rw [show j+30=j+10+20 by omega]
  exact (closing_ends h).earlier g (by decide)

theorem signal (a : Approaches P w) (h : 0<P.length) (z : j%8=2) :
    Triple (boundary P w) j ↔ Ends (boundary P w) (j+30) :=
  ⟨fun u => exactDate h u z,fun b => warn_triple ((a.thirty h j).mpr b)⟩

theorem unique (h : 0<P.length)
    (f : Triple (boundary P w) j) (g : Triple (boundary P w) k)
    (u : j%8=2) (v : k%8=2) : j=k := by
  have e := (exactDate h f u).unique (exactDate h g v)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Stride
