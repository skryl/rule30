import Rule30.PentaTollChart

/-! Emit any finite two-input Boolean vector. Each digit uses
the same spatial and temporal stride. The final packet still
retains both arguments until the last map chooses a value. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback
open Five (Device)
open Rule30.HiddenTile
set_option Elab.async false
variable {x y : Row} {p : Pair} {a f : Label} {m : Mask} {w : List Mask}

def permute (a b : Label) := Device.map (fun s => b (decode a s))
def stage (a : Label) (m : Mask) := (permute a (pre m)).seq (Device.key (key m))

def emit (f : Label) (a : Label) : List Mask → Device
  | [] => permute a f
  | m::w => (stage a m).seq (emit f (post m) w)

def observe (x : Row) (i : Nat) := run x (156*i+135) (-72*↑i-59)
def output (x : Row) (n : Nat) := (List.range n).map (observe x)
def written (w : List Mask) (p : Pair) := w.map (fun m => get m p)

theorem changes (h : Valid a) (f : Label) (p : Pair) :
    (permute a f).action (a p)=f p := by
  rw [permute,Device.apply_map,h]

theorem stageCost (a : Label) (m : Mask) : (stage a m).cost=12 := by
  rw [stage,Device.cost_seq,permute,Device.cost_map]
  rfl

theorem stageNext (h : Valid a) (m : Mask) (p : Pair) :
    (stage a m).action (a p)=post m p := by
  rw [stage,Device.apply_seq,changes h]
  rfl

theorem one (h : Valid a) (b : (stage a m).Live x y (a p)) : observe x 0=get m p := by
  have q := b.split.2
  rw [changes h,permute,Device.cost_map] at q
  have g := shows (m:=m) q
  rw [frame,drift,Fir.view_run,Fir.view,←run_add] at g
  exact g

theorem cost (f a : Label) (w : List Mask) : (emit f a w).cost=12*w.length+10 := by
  induction w generalizing a with
  | nil => rw [emit,permute,Device.cost_map];rfl
  | cons m w ih => rw [emit,Device.cost_seq,stageCost,ih,List.length_cons];omega

theorem result (h : Valid a) (f : Label) (w : List Mask) (p : Pair) :
    (emit f a w).action (a p)=f p := by
  induction w generalizing a with
  | nil => exact changes h _ _
  | cons m w ih =>
    rw [emit,Device.apply_seq,stageNext h]
    exact ih (continued m)

theorem again (x : Row) (i : Nat) : observe x (i+1)=observe (Recurrent.frame x 12) i := by
  rw [observe,observe,frame,drift,Fir.view_run,Fir.view,←run_add]
  congr 1 <;> omega

theorem reads (h : Valid a) (b : (emit f a w).Live x y (a p)) :
    output x w.length=written w p := by
  induction w generalizing a x with
  | nil => rfl
  | cons m w ih =>
    rw [emit] at b
    obtain ⟨q,r⟩ := b.split
    rw [stageCost,stageNext h] at r
    rw [output,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,written,
      List.map_cons,one (m:=m) (p:=p) (x:=x) h q]
    have u : observe x ∘ Nat.succ=observe (Recurrent.frame x 12) := by
      funext i
      rw [Function.comp_apply,Nat.succ_eq_add_one,again]
    rw [u]
    exact congrArg (List.cons (get m p)) (ih (a:=post m) (x:=Recurrent.frame x 12) (continued m) r)

end Rule30.Penta.Toll.Chart
