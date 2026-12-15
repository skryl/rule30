import Rule30.DoubleTapeDispatchForever

/-! Install a continuing program below the ray from which the
stationary tag receives its answer. Every site on or above that
ray follows the original computation forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback
open Two.Feedback.Five
set_option Elab.async false

def attach (s : Script) (x : Row) (t : Nat) :=
  FromRay.install x (1-t) t (Guarded.tape (plan s) 0)
def focus (x : Row) (t : Nat) := shift (run x t) 1
def visit (s : Script) (x : Row) (t i : Nat) :=
  shift (run x (t+time s i)) (1+position s i)

variable {s : Script} {x : Row} {t u : Nat} {q p : Bool}

theorem attach.high (s : Script) (x : Row) (t u : Nat) (i : Int) (lo : 1-(t:Int)+u≤i) :
    run (attach s x t) u i=run x u i := by
  apply light_cone
  intro j _ _
  exact FromRay.high _ _ _ _ j (by omega)

theorem attach.low (s : Script) (x : Row) (t : Nat) :
    LeftEq (focus (attach s x t) t) (Guarded.tape (plan s) 0) := by
  intro i hi
  rw [focus,shift,readFrame,attach,FromRay.low _ _ _ _ _ (by omega),
    show i+1-↑t-(1-↑t)=i by omega]

theorem attach.periodic (s : Script) (x : Row) (t i k : Nat) (pos : 0<k)
    (rep : ∀ j, i≤j → s (j+k)=s j) : Pulse.eventuallyRepeats (attach s x t) := by
  obtain ⟨a,d,hd,r⟩ := Loop.periodic s false i k pos rep
  apply Pulse.half_period t t d (min a 0+(1-t)-d) hd
  intro j lo
  have e := r (j+d-(1-t)) (by omega)
  rw [seed,Guarded.seed,if_pos (by omega),Guarded.seed,if_pos (by omega),
    show j+d-(1-t)-d=j-(1-t) by omega] at e
  rw [attach,FromRay.low _ _ _ _ _ (by omega),FromRay.low _ _ _ _ _ (by omega)]
  exact e

theorem attach.hit (s : Script) (h : Dock (run x t) 1 q p) :
    let z := focus (attach s x t) t
    Active s 0 z ∧ z 0=q ∧ z (-2)=false ∧ z (-1)=false := by
  let z := focus (attach s x t) t
  have g : z 1=true := by
    have u := h.1.head.2
    unfold z
    rw [focus,shift,attach.high _ _ _ _ _ (by omega)]
    exact u
  have a : Active s 0 z := ⟨attach.low _ _ _,g⟩
  have b : z 0=q := by
    unfold z
    rw [focus,shift,Int.zero_add,attach.high _ _ _ _ _ (by omega),h.command]
  have f := (load.full (show LeftEq z (pad 608 _) from a.input)).1
  have same (i : Int) (lo : -9728≤i) (hi : i<0) :
      z i=Direction.Cascade.profile 0 i := by
    have u := f (i+9728).toNat (by omega)
    rw [material,Rule30.Plan.Packed.pack_bit,decide_eq_true (by omega),Bool.true_and,
      show -↑(2*(8*608):Nat)+↑(i+9728).toNat=i by omega,
      show -16*↑(608:Nat)+↑(i+9728).toNat=i by omega] at u
    exact u
  refine ⟨a,b,?_,?_⟩
  · exact (same (-2) (by decide) (by decide)).trans (by decide +kernel)
  exact (same (-1) (by decide) (by decide)).trans (by decide +kernel)

theorem attach.first (s : Script) (f : First x 0 u q) (h : Dock (run x (u+9)) 1 q p) :
    First (attach s x (u+9)) 0 u q := by
  obtain ⟨a,b,c,d⟩ := hit s h
  have last : run (attach s x (u+9)) (u+9) 0=run x (u+9) 0 := by
    rw [focus,shift,show (-1:Int)+1=0 by decide] at d
    have e := h.1.head.1 15 (by decide)
    rw [show (1:Int)-16+↑(15:Nat)=0 by omega] at e
    exact d.trans (e.trans (by decide)).symm
  have same (k : Nat) (hi : k≤u+9) : run (attach s x (u+9)) k 0=run x k 0 := by
    by_cases e : k=u+9
    · exact e.symm ▸ last
    exact high _ _ _ _ _ (by omega)
  have eq (k : Nat) (lt : k≤u) : tag (attach s x (u+9)) 0 k ↔ tag x 0 k := by
    unfold tag
    exact forall_congr' fun i => forall_congr' fun v =>
      iff_of_eq (congrArg (fun bit => bit=(476:Nat).testBit i) (same _ (by omega)))
  refine ⟨(eq u (by omega)).mpr f.1,fun k lt r => f.2.1 k lt ((eq _ (by omega)).mp r),?_⟩
  change run (attach s x (u+9)) (u+9+1) 0=q
  rw [run,Rule30.step]
  change localRule (focus (attach s x (u+9)) (u+9) (-2))
    (focus (attach s x (u+9)) (u+9) (-1)) (focus (attach s x (u+9)) (u+9) 0)=q
  rw [c,d,b]
  cases q <;> decide

theorem visit.stage (s : Script) (x : Row) (t i : Nat) :
    visit s x t i=Guarded.stage (plan s) (focus x t) i := by
  funext j
  rw [visit,shift,run_add,Guarded.site,focus,readFrame,readFrame,move,shift]
  unfold position time size
  congr 1
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
