import Rule30.PentaFoldStage

/-! The autonomous hybrid state is identical to the specified
positive-copy diagram at every tick. -/
namespace Rule30.Penta.Slant.Difference.Input.Fold
open Tern (Label Covers ticks)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {Q : Type} [DecidableEq Q] (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)

theorem cycle (t : Nat) :
    marker (Lab.route p S) (model p S s t).cue=(model p S s (t+1)).cue := rfl

theorem shaft (t : Nat) :
    (fun w : Fin (ticks p S) => fun i : Fin 3 =>
      relay (arc p S s w.val i.val) (model p S s t).cue
        (model p S s t).data ((model p S s t).rack w i))=(model p S s (t+1)).rack := by
  funext w i
  simp only [model,wire,common]

theorem atPin (h : Covers S) (m : Nat) :
    choose p S s (model p S s (39*m)).cue (model p S s (39*m)).rack (Lab.site m)=
      value p S s (m/ticks p S) (m%ticks p S) := by
  have b := Nat.mod_lt m (by have := large p S;omega : 0<ticks p S)
  simp only [choose,model,markAt,dif_pos b,decide_true,Bool.true_and,cell]
  have f := pin p S s h (m/ticks p S) (m%ticks p S)
  have e : branch p S s (m/ticks p S) (m%ticks p S)=
      (fun i : Fin 3 => wire (arc p S s (m%ticks p S) i.val) (ideal p S s) (39*m) (endPin m)) := by
    funext i;simp only [branch,Nat.div_add_mod]
  rw [e] at f
  rw [show Lab.site m+1=endPin m by unfold Lab.site endPin;omega]
  exact f

theorem nextData (h : Covers S) (t : Nat) (i : Int) :
    (choose p S s (model p S s (t+1)).cue (model p S s (t+1)).rack i ||
      step (ideal p S s t) i)=ideal p S s (t+1) i := by
  by_cases e : (t+1)%39≠0 ∨ i≠Lab.site ((t+1)/39)
  · rw [show (model p S s (t+1)).cue=Rail.cue (Lab.route p S) (t+1) by rfl,
      dark _ _ _ _ _ e,Bool.false_or,equals,Lab.ordinary _ _ _ _ e]
  let m := (t+1)/39
  have g : t+1=39*m := by unfold m;omega
  have a : i=Lab.site m := by unfold m;omega
  rw [a,noInput _ _ _ _ _ g,Bool.or_false,g,atPin _ _ _ h,contact]

theorem tick (h : Covers S) (t : Nat) :
    advance p S s (model p S s t)=model p S s (t+1) := by
  simp only [advance,cycle,shaft]
  have u :
      (fun i => choose p S s (model p S s (t+1)).cue (model p S s (t+1)).rack i ||
        step (model p S s t).data i)=(model p S s (t+1)).data :=
    funext (nextData _ _ _ h t)
  rw [u]

theorem initial : begin (ticks p S)=model p S s 0 := by
  rw [model,seed];rfl

theorem agrees (h : Covers S) (t : Nat) : frame p S s t=model p S s t := by
  induction t with
  | zero => exact initial _ _ _
  | succ t ih => rw [frame,ih,tick _ _ _ h]

def output : Film := fun t => (frame p S s t).data

theorem exact (h : Covers S) : output p S s=ideal p S s := by
  funext t
  rw [output,agrees _ _ _ h];rfl

end Rule30.Penta.Slant.Difference.Input.Fold
